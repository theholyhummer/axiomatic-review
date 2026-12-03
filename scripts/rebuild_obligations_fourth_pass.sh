#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.ObligationsFourthPass$' formal/BookProofs.lean; then
    test -s review/obligations-fourth-pass-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/obligations-fourth-pass-lean.txt >> formal/BookProofs.lean
  cat review/obligations-fourth-pass-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_obligations_fourth_pass.py | tee review/obligations-fourth-pass-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/obligations-fourth-pass-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق جهات التمام والقيام والفصل: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق جهات التمام والقيام والفصل: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة. لم تفحص الصفحات بصريًا."))
p = Path("review/open-issues.md")
s = p.read_text()
s = s.replace("ثبوت مادة وحدة المطلق واتساق أصول الخصم وانطباق حد النقص على عين الشر المقصود.", "استقلال ت٥ في رد التمايز العددي المجرد، واتساق الأصول التي تزيد على مادة ب المحددة، وانطباق حد النقص على عين الشر المقصود.")
s = s.replace("إثبات شاهد السلب الجامع لكل مواد القصد والدلالة المعتبرة.", "تطبيق شرط الفصل على جميع مواد القصد والدلالة الفعلية، بعد ثبوت التوسعتين الحافظتين لجميع صيغ المادة القديمة.")
s = s.replace("إبطال الفصول العينية والدلالية غير المقتصرة على خرق تمام محفوظ.", "إبطال الفصول العينية والدلالية المستقلة عن الخرق الوجودي وعن مجرد المواد المشتركة، بعد استيفاء طرفي الخرق.")
p.write_text(s)
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## تحقيق جهات التمام والقيام والفصل\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](obligations-fourth-pass.md).\n")
p = Path("review/obligations-fourth-pass.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/obligations-fourth-pass.md review/obligations-fourth-pass-verification.txt
  git commit -m "Apply verified obligations fourth pass"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
