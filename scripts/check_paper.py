"""Check source packaging and reference consistency. This does not check mathematical proofs."""
from pathlib import Path
from hashlib import sha256
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def manuscript_revision(cff):
    """Keep the manuscript revision independent of the software release number."""
    notes = re.findall(r'^\s*notes:\s*.*?\brevision ([1-9]\d*),', cff, re.M)
    require(len(notes) == 1, 'Missing or ambiguous manuscript revision in CITATION.cff')
    versions = re.findall(r'^version:[ \t]*(["\x27]?)(\d+\.\d+\.\d+(?:-rc[1-9]\d*)?)\1[ \t]*$', cff, re.M)
    require(len(versions) == 1, 'Expected a release or release candidate in CITATION.cff')
    candidate = versions[0][1].partition('-rc')[2]
    require(not candidate or candidate == notes[0], 'Release candidate differs from manuscript revision')
    return notes[0]


def preprint_fields(tex):
    """Convert only the manuscript's abstract macros to standard arXiv notation."""
    title = re.search(r'\\title\{([^}]+)\}', tex)[1].replace('\\\\', ' ').replace('--','-')
    author = re.search(r'\\author\{([^}]+)\}', tex)[1]
    abstract = tex.split(r'\begin{abstract}')[1].split(r'\end{abstract}')[0]
    abstract = ' '.join(abstract.split()).replace('--','-')
    abstract = abstract.replace(r'\eps', r'\varepsilon').replace(r'\binom nd', r'\binom{n}{d}')
    return title, author, abstract


def check_citation_dois(path, cff, cite, meta):
    """Keep the preprint and its companion software separately citable."""
    record = json.loads((path / 'zenodo-preprint.json').read_text(encoding='utf-8'))['metadata']
    paper = record['doi']
    archives = [r['identifier'] for r in record['related_identifiers']
                if r['relation'] == 'isSupplementedBy' and r['resource_type'] == 'software']
    require(len(archives) == 1 and paper not in archives, 'Expected a distinct software DOI')
    archive = archives[0]
    software, _, preferred = cff.partition('preferred-citation:')
    entries = dict(re.findall(r'^@\w+\{(\w+),\n(.*?)^\}', cite, re.M | re.S))
    for key, doi, block in [('khanukov2026streaming', paper, preferred),
                            ('khanukov2026streamingArchive', archive, software)]:
        require(re.findall(r'^[ \t]*doi: "([^"]+)"$', block, re.M) == [doi],
                f'Check CITATION.cff DOI for {key}')
        require(re.findall(r'^\s*doi\s*=\s*\{([^}]+)\}', entries.get(key, ''), re.M) == [doi],
                f'Check BibTeX DOI for {key}')
        require('https://doi.org/' + doi in meta, f'Missing link for {key} in arXiv metadata')


def check_bundle(folder, stem, archived=False):
    path = ROOT / folder
    tex_bytes = (path / f'{stem}.tex').read_bytes()
    tex = tex_bytes.decode('utf-8')
    bib_bytes = (path / 'references.bib').read_bytes()
    bib = bib_bytes.decode('utf-8')
    records = re.findall(r'@\w+\{(\w+),', bib)
    used = {key.strip() for keys in re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}', tex)
            for key in keys.split(',')}
    require(len(records) == len(set(records)), 'Duplicate bibliography key in BibTeX')
    require(used and used == set(records), 'TeX and BibTeX keys differ')
    expected = {'main.tex': tex_bytes}
    if archived:
        items = re.findall(r'\\bibitem\{([^}]+)\}', tex)
        require(len(items) == len(used) and set(items) == used, 'Archive bibliography differs')
    else:
        require(r'\bibliography{references}' in tex, 'Missing BibTeX database')
        expected['references.bib'] = bib_bytes
    labels = re.findall(r'\\label\{([^}]+)\}', tex)
    require(len(set(labels)) == len(labels), 'Duplicate label')
    refs = set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}', tex))
    require(refs <= set(labels), f'Undefined cross-references: {refs - set(labels)}')
    with zipfile.ZipFile(path / f'{stem}-arXiv.zip') as z:
        require(sorted(z.namelist()) == sorted(expected), 'Unexpected submission ZIP contents')
        require(all(z.read(key) == value for key,value in expected.items()), 'Stale submission ZIP')
    meta = (path / 'arXiv-metadata.txt').read_text(encoding='ascii')
    require('Dmitry Khanukov' in meta and 'Dmitry Khanukov' in tex, 'Author mismatch')
    if not archived:
        title, author, abstract = preprint_fields(tex)
        for heading, value in (('Title',title), ('Authors',author), ('Abstract',abstract)):
            require(heading+'\n'+value+'\n\n' in meta, f'Check preprint field {heading}')
        require(author == 'Dmitry Khanukov' and tex.count(r'\author{') == 1, 'Check authorship')
        require(len(abstract) <= 1920, 'Check abstract length')
        cff = (ROOT / 'CITATION.cff').read_text()
        cite = (path / 'cite-this-work.bib').read_text()
        check_citation_dois(path, cff, cite, meta)
        require(title in cff and title in cite, 'Title mismatch')
        rev = manuscript_revision(cff)
        require(all('revision '+rev+',' in entry for entry in (cff, cite)), 'Revision mismatch')
        proof = (ROOT / 'PROOF.md').read_text()
        require('tex-sha256 '+sha256(tex_bytes).hexdigest() in proof, 'Regenerate PROOF.md')
        require('Revision '+rev+' ' in proof, 'Check Markdown revision')
        require(proof.startswith('# '+title+'\n'), 'Check proof title')
        require(re.search(r'^### Lemma [0-9]+ \(Transfer by concentration on each fiber\)$', proof, re.M),
                'Missing transfer lemma')
        require('TODO' not in tex and 'FIXME' not in tex, 'Unresolved placeholder')
    require('AI Disclosure' in tex, 'Missing disclosure')
    pdf = (path / f'{stem}.pdf').read_bytes()
    require(pdf.startswith(b'%PDF-') and pdf.rstrip().endswith(b'%%EOF'), 'Invalid PDF header or footer')
    print(f'{stem} - {len(used)} cited records, {len(refs)} cross-reference keys, matching sources')


if __name__ == '__main__':
    check_bundle('note', 'Streaming-AI-short')
    check_bundle('archive/paper', 'Streaming-AI', archived=True)
