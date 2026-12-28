#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1798416000}"
for pass in 1 2; do
  xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build paper/Streaming-AI.tex > "build/pass-${pass}.txt" || {
      tail -60 "build/pass-${pass}.txt"
      exit 1
    }
done
if grep -E 'undefined references|undefined citations|Citation .* undefined|Reference .* undefined|Missing character|Overfull' build/pass-2.txt; then
  echo 'Unresolved reference, missing glyph or layout problem in the second pass' >&2
  exit 1
fi
test -s build/Streaming-AI.pdf
grep 'Output written on' build/pass-2.txt
