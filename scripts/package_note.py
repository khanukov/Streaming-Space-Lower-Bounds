"""Rebuild the article and copy the PDF and source package into note/."""
from pathlib import Path
import re
from check_paper import preprint_fields
from shutil import copyfile
from subprocess import run
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
if __name__ == '__main__':
    run(['bash', 'scripts/build_paper.sh'], cwd=ROOT, check=True)
    from sys import executable
    run([executable, '-B', 'scripts/render_proof.py'], cwd=ROOT, check=True)
    target = ROOT / 'note'
    source = ROOT / 'build' / 'paper'
    title, author, abstract = preprint_fields((source / 'main.tex').read_text())
    pages = re.search(r'Output written on main\.pdf \((\d+) pages', (source / 'pass-3.txt').read_text())[1]
    meta = target / 'arXiv-metadata.txt'
    fields = meta.read_text(encoding='ascii')
    for name, value in (('Title',title), ('Authors',author),('Abstract',abstract)):
        fields = re.sub('^'+name+r'\n.*?(?=\n\n)',lambda _: name+'\n'+value,fields, flags=re.M|re.S)
    fields = re.sub(r'Comments\n\d+ pages', 'Comments\n'+pages+' pages', fields)
    meta.write_text(fields, encoding='ascii')
    copyfile(source / 'main.pdf', target / 'Streaming-AI-short.pdf')
    with ZipFile(target / 'Streaming-AI-short-arXiv.zip', 'w') as z:
        for name in ('main.tex', 'references.bib'):
            entry = ZipInfo(name, date_time=(2026, 12, 28, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, (source / name).read_bytes(), compress_type=ZIP_DEFLATED)
