#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.CausalSequentIndependence$' formal/BookProofs.lean; then
    test -s review/causal-sequent-independence-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/causal-sequent-independence-lean.txt >> formal/BookProofs.lean
  cat review/causal-sequent-independence-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  printf "Verified changed paragraphs: 0\n" > review/causal-sequent-independence-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/causal-sequent-independence-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق استقلال نتيجة الجبر القبلي: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق استقلال نتيجة الجبر القبلي: نجح فحص {proofs} تصريحًا ولم يغير وورد."))
p = Path("review/open-issues.md")
s = p.read_text()
lines = s.splitlines()
for i, line in enumerate(lines):
    if line.startswith("| ٢ |"):
        lines[i] = "| ٢ | م11: ثبت عدم استلزام تمام الكفاية المحلية ومعلولية الحادث وانتفاء الدور للجبر القبلي حتى مع ماض غير خال وقانون توقف مشترك وبديلين متقابلين. ثبت الجبر بضم حسن تأسيس ترتيب التوقف، ولا يثبت حسن التأسيس من مجرد تمام العلة. لا شهادة إغلاق. [التحقيق](causal-sequent-independence.md) |"
p.write_text("\n".join(lines) + "\n")
p = Path("review/causal-sequent-independence.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا ولم يغير وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv formal/verification.txt review/CONTINUATION.md review/open-issues.md review/causal-sequent-independence.md review/causal-sequent-independence-verification.txt
  git commit -m "Apply verified causal sequent independence"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
