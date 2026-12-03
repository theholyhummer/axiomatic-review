#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.IndividuationMaterialAudit$' formal/BookProofs.lean; then
    test -s review/individuation-material-audit-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/individuation-material-audit-lean.txt >> formal/BookProofs.lean
  cat review/individuation-material-audit-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_individuation_material_audit.py | tee review/individuation-material-audit-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/individuation-material-audit-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق تجدد مادة التشخص ووحدة المرجع: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق تجدد مادة التشخص ووحدة المرجع: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة."))
p = Path("review/open-issues.md")
s = p.read_text()
lines = s.splitlines()
for i, line in enumerate(lines):
    if line.startswith("| ١ |") and "ق١٣–ق١٤" in line:
        lines[i] = "| ١ | ق١٣–ق١٤: استلزام الانعدام في الوسط انتفاء عين مادة التشخص اللاحقة في الرتبة الأولى. ثبت امتناع وحدة المرجع عند تحقق هذا الانتفاء، وثبت منع التعيين بالمواد المشتركة ومنع النقل المتصل عند انتفاء حامله. [التحقيق](individuation-material-audit.md) |"
p.write_text("\n".join(lines) + "\n")
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## تحقيق تجدد مادة التشخص ووحدة المرجع\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](individuation-material-audit.md).\n")
p = Path("review/individuation-material-audit.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/individuation-material-audit.md review/individuation-material-audit-verification.txt
  git commit -m "Apply verified individuation material audit"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
