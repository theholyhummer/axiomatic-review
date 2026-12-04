#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.ChoiceDisjunctionClosure$' formal/BookProofs.lean; then
    test -s review/choice-disjunction-closure-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/choice-disjunction-closure-lean.txt >> formal/BookProofs.lean
  cat review/choice-disjunction-closure-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  printf "Verified changed paragraphs: 0\n" > review/choice-disjunction-closure-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/choice-disjunction-closure-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق تعين طرف الاختيار من انغلاق الكفاية: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق تعين طرف الاختيار من انغلاق الكفاية: نجح فحص {proofs} تصريحًا ولم يغير وورد."))
p = Path("review/open-issues.md")
s = p.read_text()
lines = s.splitlines()
for i, line in enumerate(lines):
    if line.startswith("| ٢ |"):
        lines[i] = "| ٢ | ثبت رد م14 وقيود م16 في المتن. م3 وم7 وم12: ثبت تعين طرف الاختيار من لزوم انحصار الطرفين في جميع المجالات المغلقة أو في الوقائع المشتركة لكل موردين، دون فرض توليد جميع الوقائع. بقي عدم ثبوت هذا الانحصار من قواعد الكفاية نفسها أو مسلك آخر للجبر القبلي. [التحقيق](choice-disjunction-closure.md) |"
p.write_text("\n".join(lines) + "\n")
p = Path("review/choice-disjunction-closure.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا ولم يغير وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv formal/verification.txt review/CONTINUATION.md review/open-issues.md review/choice-disjunction-closure.md review/choice-disjunction-closure-verification.txt
  git commit -m "Apply verified choice disjunction closure"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
