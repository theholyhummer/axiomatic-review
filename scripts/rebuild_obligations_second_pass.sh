#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.ObligationsSecondPass$' formal/BookProofs.lean; then
    test -s review/obligations-second-pass-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/obligations-second-pass-lean.txt >> formal/BookProofs.lean
  cat review/obligations-second-pass-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_obligations_second_pass.py | tee review/obligations-second-pass-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/obligations-second-pass-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة استكمال الملازمات الكمية والرتبية: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة استكمال الملازمات الكمية والرتبية: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة. لم تفحص الصفحات بصريًا."))
p = Path("review/open-issues.md")
p.write_text(p.read_text() + "\nاستُكملت الملازمات المحددة في [دفتر الاستكمال](obligations-second-pass.md)، وتبقى بقية جهات الباب قيد التحقيق حتى تمام البرهنة.\n")
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## استكمال الملازمات الكمية والرتبية\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](obligations-second-pass.md).\n")
p = Path("review/obligations-second-pass.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/obligations-second-pass.md review/obligations-second-pass-verification.txt
  git commit -m "Apply verified obligations second pass"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
