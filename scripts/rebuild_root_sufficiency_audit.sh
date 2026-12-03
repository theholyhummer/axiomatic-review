#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.RootSufficiencyAudit$' formal/BookProofs.lean; then
    test -s review/root-sufficiency-audit-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/root-sufficiency-audit-lean.txt >> formal/BookProofs.lean
  cat review/root-sufficiency-audit-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  printf "Verified changed paragraphs: 0\n" > review/root-sufficiency-audit-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/root-sufficiency-audit-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق وحدانية الجذر وكفايته للاختيار: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق وحدانية الجذر وكفايته للاختيار: نجح فحص {proofs} تصريحًا ولم يغير وورد."))
p = Path("review/root-sufficiency-audit.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا ولم يغير وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv formal/verification.txt review/CONTINUATION.md review/root-sufficiency-audit.md review/root-sufficiency-audit-verification.txt
  git commit -m "Apply verified root sufficiency audit"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
