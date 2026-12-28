"""Render the current article as GitHub Markdown after build_paper.sh.

This is a renderer for the notation and environments of this manuscript.
The LaTeX file and BibTeX database are the authoritative sources.
"""
import re
from pathlib import Path
from hashlib import sha256
from check_paper import manuscript_revision

ROOT = Path(__file__).resolve().parents[1]
NOTE = ROOT / 'note'
tex = (NOTE / 'Streaming-AI-short.tex').read_text()
aux = (ROOT / 'build/paper/main.aux').read_text()
if (ROOT / 'build/paper/main.tex').read_text() != tex:
    raise SystemExit("Rebuild the article first")
numbers = dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}', aux))
cites = dict(re.findall(r'\\bibcite\{([^}]+)\}\{\{(\d+)\}', aux))
doc = tex.split(r'\begin{abstract}')[1].split(r'\end{document}')[0]
doc = doc.replace(r"\v{s}",'š').replace(r'G\"o\"os',"Göös")
doc = doc.replace(r'\end{abstract}', '').replace('~', ' ').replace('--', '–')
doc = re.sub(r'\\eqref\{(\w+)\}', lambda a: '('+numbers[a[1]]+')', doc)
doc = re.sub(r'\\ref\{(\w+)\}', lambda a: numbers[a[1]], doc)


def cite(m):
    keys = [k.strip() for k in m[2].split(',')]
    ref = ', '.join(cites[k] for k in keys)
    if m[1]:
        ref += ', '+m[1]
    return '[' + ref + '](note/references.bib)'


doc = re.sub(r'\\cite(?:\[([^]]*)\])?\{([^}]+)\}', cite, doc)
doc = re.sub(r'\\href\{([^}]+)\}\{\\texttt\{([^}]+)\}\}', r'[\2](\1)', doc)
doc = re.sub(r'\\begingroup.*?\\endgroup', r'## References\n\n'
             r'See the [numbered list](note/Streaming-AI-short.pdf) and [BibTeX database](note/references.bib).',
             doc, flags=re.S)
doc = re.sub(r'\\emph\{([^}]+)\}', r'*\1*', doc)
doc = re.sub(r'\\lab\{([^}]+)\}', r'\n\n#### \1\n\n', doc)
doc = re.sub(r'\\begin\{proof\}(?:\[([^]]+)\])?',
             lambda m: '\n\n**' + (m[1] or 'Proof') + '.** ', doc)
doc = doc.replace(r'\end{proof}', '\n\n').replace(r'\hfill\qedsymbol', '')


def thm(m):
    name = ('Lemma' if m[1] == 'transferlemma' else m[1].capitalize()) + ' ' + numbers[m[3]]
    return '\n\n### ' + name + (' ('+m[2]+')' if m[2] else '') + '\n\n'


types = 'theorem|lemma|corollary|proposition|transferlemma'
doc = re.sub(r'\\begin\{('+types+r')\}(?:\[([^]]+)\])?\\label\{(\w+)\}', thm, doc)
doc = re.sub(r'\\end\{(?:'+types+r')\}', '\n\n', doc)
doc = doc.replace(r'\section*{AI Disclosure}', '## AI Disclosure\n')
sec = sub = 0
body = []
for line in doc.splitlines():
    if line == r'\appendix':
        sec = 64
        continue
    heading = re.match(r'^\\(sub)?section\{([^}]+)\}', line)
    if heading:
        if heading[1]:
            sub += 1
        else:
            sec += 1
            sub = 0
        num = str(sec) if sec < 64 else chr(sec)
        if sub:
            num += '.'+str(sub)
        line = ('### ' if sub else '## ') + num + '. ' + heading[2] + '\n'
    body.append(line)
doc = '\n'.join(body)
def tabular(match):
    table = match[0].split(r'\toprule')[1].split(r'\bottomrule')[0].strip()
    width = table.splitlines()[0].count(' & ')+1
    rows = []
    for row in table.splitlines():
        if row == r'\midrule':
            rows.append('|'+ ' --- |'*width)
            continue
        if not row.endswith(r'\\') or row.count(' & ')+1 != width:
            raise SystemExit('Unexpected TeX table row '+row)
        rows.append('| '+row[:-2].replace(' & ', ' | ')+' |')
    return '\n\n'+'\n'.join(rows)+'\n\n'


doc = re.sub(r'\\begin\{center\}.*?\\end\{center\}', tabular, doc, flags=re.S)
doc = doc.replace(r'\begin{itemize}', '\n').replace(r'\end{itemize}', '\n\n').replace(r'\item ', '- ')
doc = re.sub(r'(?<!\\)\\\[(.*?)\\\]', lambda m: '\n\n$$\n'+m[1].strip()+'\n$$\n\n',
             doc, flags=re.S)
doc = doc.replace(r'\begin{align}', '').replace(r'\end{align}', '')
doc = re.sub(r'\\begin\{equation\}\\label\{(\w+)\}(.*?)\\end\{equation\}',
             lambda m: '\n\n$$\n'+m[2].strip()+'\\tag{'+numbers[m[1]]+'}\n$$\n\n', doc, flags=re.S)
doc = re.sub(r'^ (.*)\\label\{(\w+)\}(?:\\\\)?$', lambda m:
             '\n\n$$\n'+m[1].replace('&&',r'\qquad ').replace('&','')+r'\tag{'+numbers[m[2]]+'}\n$$\n\n',
             doc, flags=re.M)
macros = {'eps':r'\varepsilon', 'F':r'\mathbb{F}_2', 'AI':r'\mathrm{AI}',
          'cX':r'\mathcal{X}', 'cT':r'\mathcal{T}', 'TV':r'\mathrm{TV}',
          'rk':r'\operatorname{rank}', 'E':r'\mathbb{E}', 'RM':r'\mathrm{RM}',
          'GL':r'\mathrm{GL}', 'KL':r'D_{\mathrm{KL}}', 'HH':r'\mathcal{H}'}
doc = re.sub(r'\\([A-Za-z]+)', lambda m: macros.get(m[1], m[0]), doc)
doc = doc.replace(r'\binom nd',r'\binom{n}{d}').replace(r'\mathbb R',r'\mathbb{R}')
doc = doc.replace(r'\operatorname{Var}',r'\mathrm{Var}')
doc = doc.replace(r'\begin{smallmatrix}', r'\begin{matrix}').replace(r'\end{smallmatrix}', r'\end{matrix}')
doc = re.sub(r'\{\\rm (\w+)\}', r'{\\mathrm{\1}}',doc)
doc = doc.replace(r'{\bf1}',r'\mathbf{1}')
doc = doc.replace(r'\\[2pt]',r'\\')
doc = re.sub(r'\*\*Proof\.\*\* *\n(?!\n)', '**Proof.** ', doc)
doc = re.sub(r'[ \t]+\n', '\n', doc)
doc = re.sub(r'\n\s*\n+', '\n\n', doc)
# Keep each inline expression on one line and each display in a single block.
blocks = doc.split('$$')
if len(blocks) % 2 != 1:
    raise SystemExit('Unbalanced display delimiters')
for i, block in enumerate(blocks):
    if i % 2:
        if '$' in block or '\n\n' in block:
            raise SystemExit('Check display '+block)
        blocks[i] = '\n'+block.strip()+'\n'
    else:
        chunks=block.split('$')
        if len(chunks)%2 != 1:
            raise SystemExit('Unbalanced inline delimiters')
        for j in range(1,len(chunks),2):
            chunks[j]=' '.join(chunks[j].split())
        blocks[i]='$'.join(chunks)
doc='$$'.join(blocks)
for expr in re.findall(r'\$\$(.*?)\$\$|\$([^$]+)\$',doc,re.S):
    clean=''.join(expr).replace(r'\{','').replace(r'\}','')
    if clean.count('{')!=clean.count('}'):
        raise SystemExit('Unbalanced braces in '+clean)
if re.search(r'\\(?:ref|cite|label|lab|eqref|section|appendix|item)\b', doc):
    raise SystemExit('Unrendered LaTeX command')
if re.search(r'\\(?:begin|end)\{(?:transferlemma|tabular|center)\}',doc):
    raise SystemExit('Unrendered table or transfer lemma')
# Different hyperref releases use different internal destination names.
# Match the numbered displays in source order against both the printed
# numbers in the aux file and the Markdown tags. All displays in these
# two environments in this manuscript have consecutive, explicit labels.
equations = []
for env, body in re.findall(r'\\begin\{(equation|align)\}(.*?)\\end\{\1\}', tex, re.S):
    rows = body.split(r'\\') if env == 'align' else [body]
    for row in rows:
        keys = re.findall(r'\\label\{([^}]+)\}', row)
        if len(keys) != 1 or keys[0] not in numbers:
            raise SystemExit('Expected one resolved equation label per row')
        equations.append(numbers[keys[0]])
tags = re.findall(r'\\tag\{([^}]+)\}', doc)
expected = [str(i+1) for i in range(len(equations))]
if not equations or equations != expected or tags != expected:
    raise SystemExit(f'Check equation numbering. TeX {equations}, Markdown {tags}')
revision = manuscript_revision((ROOT / 'CITATION.cff').read_text())
header = f"""# Streaming Space for Spanning Partitions of Reed-Muller and Grassmann Codes

**Dmitry Khanukov** · Revision {revision} · 28 December 2026

[Typeset article](note/Streaming-AI-short.pdf) · [Source](note/Streaming-AI-short.tex) · [Formalization map](VERIFICATION.md)

## Abstract

"""
header += '<!-- tex-sha256 '+sha256(tex.encode()).hexdigest()+' -->\n\n'
(ROOT / 'PROOF.md').write_text(header+doc.strip()+'\n')
