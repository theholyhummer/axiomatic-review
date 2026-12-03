#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.NumericalRestoration$' formal/BookProofs.lean; then
    test -s review/numerical-restoration-repair-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/numerical-restoration-repair-lean.txt >> formal/BookProofs.lean
  cat review/numerical-restoration-repair-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_numerical_restoration_repair.py | tee review/numerical-restoration-repair-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/numerical-restoration-repair-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحرير ملاك الهوية والنقل عبر الانعدام: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحرير ملاك الهوية والنقل عبر الانعدام: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة."))
p = Path("review/open-issues.md")
s = p.read_text()
s = s.replace("استلزام الهوية العددية بقاء حامل عبر الانقطاع، وإبطال فرض وحدة المرجع دون استمرار.", "ق١٣–ق١٤: لزوم تحقق جهة الوحدة العينية في الوسط من وحدة المرجع الطرفية نفسها؛ ثبت منع كفاية الوصف المشترك ومنع النقل المتصل عند انعدام حامله، وبقي فرض الوحدة غير المتصلة. [التحقيق](numerical-restoration-repair.md)")
p.write_text(s)
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## تحرير ملاك الهوية والنقل عبر الانعدام\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](numerical-restoration-repair.md).\n")
p = Path("review/numerical-restoration-repair.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/numerical-restoration-repair.md review/numerical-restoration-repair-verification.txt
  git commit -m "Apply verified numerical restoration repair"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
