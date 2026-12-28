"""Check source packaging and reference consistency. This does not check mathematical proofs."""
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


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
    require('AI Disclosure' in tex, 'Missing disclosure')
    pdf = (path / f'{stem}.pdf').read_bytes()
    require(pdf.startswith(b'%PDF-') and pdf.rstrip().endswith(b'%%EOF'), 'Invalid PDF header or footer')
    print(f'{stem} - {len(used)} cited records, {len(refs)} cross-reference keys, matching sources')


if __name__ == '__main__':
    check_bundle('note', 'Streaming-AI-short')
    check_bundle('archive/paper', 'Streaming-AI', archived=True)
