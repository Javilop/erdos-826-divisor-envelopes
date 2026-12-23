#!/usr/bin/env bash
# Run in an isolated directory. The supplied PDF is never overwritten.
set -euo pipefail
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp paper.tex "$build/"
inspect_pdf() {
  pdftotext -layout "$1" "$build/text"
  python3 -B - "$build/text" <<'PY'
from pathlib import Path
import sys
import unicodedata
s = unicodedata.normalize("NFKC",Path(sys.argv[1]).read_text())
for w in ("A sharp sieve criterion for divisor bounds", "Theorem 1", "Lemma 1", "Theorem 2", "Lemma 4", "Theorem 3", "Proof and verification scope", "References"):
    if w not in " ".join(s.split()):
        sys.exit("Missing text: "+w)
if any(w in s for w in ("\0", "\ufffd", "??")):
    sys.exit("Invalid characters or unresolved references")
print("Checked text on", len(s.rstrip("\n\f").split("\f")), "pages.")
PY
}
inspect_pdf paper.pdf
cd "$build"
if command -v tectonic >/dev/null; then
  tectonic --keep-logs --keep-intermediates paper.tex
else
  for i in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex > console.log || { tail -60 console.log; exit 1; }
    cp paper.log "pass$i.log"
    if grep -E 'Missing character:|^!' "pass$i.log"; then exit 1; fi
  done
fi
if grep -E 'LaTeX Warning:|^!|Missing character:|undefined references' paper.log; then exit 1; fi
grep -E 'Overfull|Underfull' paper.log || true
inspect_pdf paper.pdf
echo "Document build complete. This does not verify the mathematics."
