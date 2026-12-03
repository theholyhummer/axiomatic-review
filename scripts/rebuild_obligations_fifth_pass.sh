#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.ObligationsFifthPass$' formal/BookProofs.lean; then
    test -s review/obligations-fifth-pass-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/obligations-fifth-pass-lean.txt >> formal/BookProofs.lean
  cat review/obligations-fifth-pass-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_obligations_fifth_pass.py | tee review/obligations-fifth-pass-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/obligations-fifth-pass-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة استكمال فصل الهوية والمحتوى والنقل: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة استكمال فصل الهوية والمحتوى والنقل: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة. لم تفحص الصفحات بصريًا."))
p = Path("review/open-issues.md")
s = p.read_text()
s = s.replace("تعميم شرط استعادة المرجع على جميع أنحاء العلم المدعى وإثبات مناط البساطة المطلوب.", "تطبيق الفصل بين المحتويات على جميع أنحاء العلم المدعى وإثبات مناط البساطة؛ استغني عن دالة الاستعادة الكلية.")
s = s.replace("تحقيق شرط الفصل والاتساق في المواد الفعلية، ومقابلة صيغ الجسور والاعتراضات ذات المعادلات.", "تحقيق شرط الفصل والاتساق في المواد الفعلية، واستكمال بقية الاعتراضات بعد مقابلة صيغ الجسور 16910–16921.")
p.write_text(s)
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## استكمال فصل الهوية والمحتوى والنقل\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](obligations-fifth-pass.md).\n")
p = Path("review/obligations-fifth-pass.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/obligations-fifth-pass.md review/obligations-fifth-pass-verification.txt
  git commit -m "Apply verified obligations fifth pass"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
