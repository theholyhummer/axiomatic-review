#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.ConcurrentSpecification$' formal/BookProofs.lean; then
    test -s review/concurrent-specification-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/concurrent-specification-lean.txt >> formal/BookProofs.lean
  cat review/concurrent-specification-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_concurrent_specification.py | tee review/concurrent-specification-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/concurrent-specification-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق التخصيص المقارن والسبق القوامي: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق التخصيص المقارن والسبق القوامي: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة."))
p = Path("review/open-issues.md")
s = p.read_text()
lines = s.splitlines()
for i, line in enumerate(lines):
    if line.startswith("| ٢ |"):
        lines[i] = "| ٢ | م9 وم11: استلزام التقدم القوامي للتخصيص كفاية المادة السابقة زمانا على نفس فعل الاختيار. ثبت منع التخصيص الذاتي وحكم النزول الحسن التأسيس وانتقال كفاية مجموع المواد وموضع أول اختلاف. [التحقيق](concurrent-specification.md) |"
p.write_text("\n".join(lines) + "\n")
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## تحقيق التخصيص المقارن والسبق القوامي\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](concurrent-specification.md).\n")
p = Path("review/concurrent-specification.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/concurrent-specification.md review/concurrent-specification-verification.txt
  git commit -m "Apply verified concurrent specification"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
