#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.AggregateCausalExternality$' formal/BookProofs.lean; then
    test -s review/aggregate-causal-externality-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/aggregate-causal-externality-lean.txt >> formal/BookProofs.lean
  cat review/aggregate-causal-externality-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  printf "Verified changed paragraphs: 0\n" > review/aggregate-causal-externality-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/aggregate-causal-externality-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق علة مجموع الاختلافات: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق علة مجموع الاختلافات: نجح فحص {proofs} تصريحًا ولم يغير وورد."))
p = Path("review/open-issues.md")
s = p.read_text()
lines = s.splitlines()
for i, line in enumerate(lines):
    if line.startswith("| ٢ |"):
        lines[i] = "| ٢ | م6 وم11 أو م9 وم10: ثبت الجبر من استيفاء جهات التوقف وحسن تأسيسها، وثبت مسلك بديل يستغني عن حسن التأسيس عند وجود موجب تام مشترك سابق قواما على جميع أعضاء مجموع الاختلافات. لم يثبت الانتقال من علة الكل إلى جهة سابقة على كل عضو. [التحقيق](aggregate-causal-externality.md) |"
p.write_text("\n".join(lines) + "\n")
p = Path("review/aggregate-causal-externality.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا ولم يغير وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv formal/verification.txt review/CONTINUATION.md review/open-issues.md review/aggregate-causal-externality.md review/aggregate-causal-externality-verification.txt
  git commit -m "Apply verified aggregate causal externality"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
