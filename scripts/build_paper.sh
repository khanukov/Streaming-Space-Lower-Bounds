#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1798416000}"
for source in paper/Streaming-AI.tex note/Streaming-AI-short.tex; do
  stem=$(basename "$source" .tex)
  for pass in 1 2; do
    log="build/$stem-pass-$pass.txt"
    xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
      -output-directory=build "$source" > "$log" || {
        tail -60 "$log"
        exit 1
      }
  done
  if grep -E 'undefined references|undefined citations|Citation .* undefined|Reference .* undefined|Missing character|Overfull' "$log"; then
    echo "Unresolved reference, missing glyph or layout problem in $source" >&2
    exit 1
  fi
  test -s "build/$stem.pdf"
  grep 'Output written on' "$log"
done
