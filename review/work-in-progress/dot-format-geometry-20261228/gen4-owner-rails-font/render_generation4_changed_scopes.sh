#!/bin/bash
set -euo pipefail
host="$1"
expected="$2"
out="$3"
mkdir -p "$out"
test "$(sha256sum "$host" | cut -d' ' -f1)" = "$expected"
# Actual final Word excerpts: exact original native content, renderer only, no source edits.
for a in 253B8ACC 34CDEDFD 33F7ECEB 2078A395 65F7B9EF; do
  echo "RENDER $a"
  python restored-root/renderer/render_excerpt.py "$host" "$out/$a" --anchor "$a" --before 1 --after 1 > "$out/$a.log" 2>&1
  mkdir -p "$out/$a-pages"
  pdftoppm -r 90 -png "$out/$a.pdf" "$out/$a-pages/page"
  pdffonts "$out/$a.pdf" > "$out/$a.pdffonts.txt"
  pdftotext -layout "$out/$a.pdf" "$out/$a.txt"
  echo "DONE $a $(pdfinfo "$out/$a.pdf"|grep Pages)"
done
