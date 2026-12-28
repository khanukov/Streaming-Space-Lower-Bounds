#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1798502400}"
mkdir -p build/paper
cp note/Streaming-AI-short.tex build/paper/main.tex
cp note/references.bib build/paper/
cd build/paper
for i in 1 2 3; do
  pdflatex -file-line-error -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex > "pass-$i.txt" || {
    tail -40 "pass-$i.txt"
    exit 1
  }
  if [[ $i == 1 ]]; then bibtex main; fi
done
if grep -E 'undefined references|undefined citations|Citation .* undefined|Reference .* undefined|Missing character|Overfull|LaTeX Warning' pass-3.txt; then
  echo "Check cross references and layout in the final pass." >&2
  exit 1
fi
test -s main.pdf
grep "Output written" pass-3.txt
