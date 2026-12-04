#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.CausalGenerationClosure$' formal/BookProofs.lean; then
    test -s review/causal-generation-closure-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/causal-generation-closure-lean.txt >> formal/BookProofs.lean
  cat review/causal-generation-closure-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  printf "Verified changed paragraphs: 0\n" > review/causal-generation-closure-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/causal-generation-closure-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق التوليد العلي واصغر تحقق مغلق: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق التوليد العلي واصغر تحقق مغلق: نجح فحص {proofs} تصريحًا ولم يغير وورد."))
p = Path("review/open-issues.md")
s = p.read_text()
lines = s.splitlines()
for i, line in enumerate(lines):
    if line.startswith("| ٢ |"):
        lines[i] = "| ٢ | م11: ثبت الجبر من الأصل التوليدي الأضعف من حسن تأسيس كل حافة: امتناع مجموع غير خال من المتحققات لا يتولد عضو منه من الماضي أو من مواد خارجة عنه. ثبت تكافؤ الأصل مع أصغر تحقق مغلق، وبقي استلزامه من تمام العلية في المتن غير ثابت. [التحقيق](causal-generation-closure.md) |"
p.write_text("\n".join(lines) + "\n")
p = Path("review/causal-generation-closure.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا ولم يغير وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv formal/verification.txt review/CONTINUATION.md review/open-issues.md review/causal-generation-closure.md review/causal-generation-closure-verification.txt
  git commit -m "Apply verified causal generation closure"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
