"""Check the manuscript bundle, links to cited literature and the source archive."""
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / 'paper'


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    tex_bytes = (PAPER / 'Streaming-AI.tex').read_bytes()
    tex = tex_bytes.decode('utf-8')
    bib = (PAPER / 'references.bib').read_text(encoding='utf-8')
    records = re.findall(r'@\w+\{(\w+),', bib)
    items = re.findall(r'\\bibitem\{([^}]+)\}', tex)
    used = {key.strip() for keys in re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}', tex)
            for key in keys.split(',')}
    require(len(items) == len(set(items)), 'Duplicate bibliography key in TeX')
    require(len(records) == len(set(records)), 'Duplicate bibliography key in BibTeX')
    require(used and used == set(items) == set(records), 'TeX and BibTeX keys differ')
    for key, value in re.findall(r'\b(doi|url)=\{([^}]+)\}', bib):
        require(value in tex, f'Missing {key} in manuscript: {value}')
    labels = set(re.findall(r'\\label\{([^}]+)\}', tex))
    refs = set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}', tex))
    require(refs <= labels, f'Undefined cross-references: {refs - labels}')
    with zipfile.ZipFile(PAPER / 'Streaming-AI-arXiv.zip') as z:
        require(z.namelist() == ['main.tex'], 'arXiv archive must contain main.tex only')
        require(z.read('main.tex') == tex_bytes, 'arXiv source differs from manuscript')
    meta = (PAPER / 'arXiv-metadata.txt').read_text(encoding='ascii')
    require('Dmitry Khanukov' in meta and 'Dmitry Khanukov' in tex, 'Author mismatch')
    require('AI Disclosure' in tex, 'Check AI disclosure')
    pdf = (PAPER / 'Streaming-AI.pdf').read_bytes()
    require(pdf.startswith(b'%PDF-') and pdf.rstrip().endswith(b'%%EOF'), 'Invalid PDF header or footer')
    print(f'{len(used)} cited records, {len(refs)} cross-reference keys, matching arXiv source')


if __name__ == '__main__':
    main()
