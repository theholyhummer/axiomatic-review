#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.ObligationsThirdPass$' formal/BookProofs.lean; then
    test -s review/obligations-third-pass-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/obligations-third-pass-lean.txt >> formal/BookProofs.lean
  cat review/obligations-third-pass-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_obligations_third_pass.py | tee review/obligations-third-pass-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/obligations-third-pass-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق حصر الجسور والصفات والمحتويات: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق حصر الجسور والصفات والمحتويات: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة. لم تفحص الصفحات بصريًا."))
p = Path("review/open-issues.md")
p.write_text(p.read_text() + "\nاستُكملت ملازمة الحصر المحلية في ٩ وحصر الجسور المنتجة في ١١ و١٣ تحت فروضها المعينة، وعُممت ملازمة تمييز المحتويات في ٨، في [دفتر الحصر](obligations-third-pass.md). لا يعاد طلب هذه الملازمات بقدر ما ثبت؛ تبقى الجهات الأخرى المفصلة فيه وفي دفتر التحقيق.\n")
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## تحقيق حصر الجسور والصفات والمحتويات\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](obligations-third-pass.md).\n")
p = Path("review/obligations-third-pass.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/obligations-third-pass.md review/obligations-third-pass-verification.txt
  git commit -m "Apply verified obligations third pass"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
