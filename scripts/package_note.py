"""Rebuild the article and copy the PDF and source package into note/."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
if __name__ == '__main__':
    run(['bash', 'scripts/build_paper.sh'], cwd=ROOT, check=True)
    target = ROOT / 'note'
    source = ROOT / 'build' / 'paper'
    copyfile(source / 'main.pdf', target / 'Streaming-AI-short.pdf')
    with ZipFile(target / 'Streaming-AI-short-arXiv.zip', 'w') as z:
        for name in ('main.tex', 'references.bib'):
            entry = ZipInfo(name, date_time=(2026, 12, 27, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, (source / name).read_bytes(), compress_type=ZIP_DEFLATED)
