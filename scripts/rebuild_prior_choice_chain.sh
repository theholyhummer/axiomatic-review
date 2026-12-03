#!/usr/bin/env bash
set -euo pipefail
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for attempt in 1 2 3 4 5; do
  git fetch origin main
  git reset --hard origin/main
  if grep -q '^namespace WaslFasl.PriorChoiceChain$' formal/BookProofs.lean; then
    test -s review/prior-choice-chain-verification.txt
    sh formal/check.sh
    exit 0
  fi
  cat review/prior-choice-chain-lean.txt >> formal/BookProofs.lean
  cat review/prior-choice-chain-scope.tsv >> formal/scope.tsv
  sh formal/check.sh | tee "$RUNNER_TEMP/verification.txt"
  cp "$RUNNER_TEMP/verification.txt" formal/verification.txt
  python3 scripts/apply_prior_choice_chain.py | tee review/prior-choice-chain-verification.txt
  python3 - <<'PY'
from pathlib import Path
import re
report = Path("review/prior-choice-chain-verification.txt").read_text()
count = re.search(r"Verified changed paragraphs: (\d+)", report).group(1)
proofs = re.search(r"(\d+) Lean source declarations audited", Path("formal/verification.txt").read_text()).group(1)
p = Path("review/CONTINUATION.md")
s = p.read_text()
old = "حالة تحقيق نهاية التخصيص وسريان الايجاب القبلي: مرشحات قبل فحص النواة وتوليد وورد."
assert old in s
p.write_text(s.replace(old, f"حالة تحقيق نهاية التخصيص وسريان الايجاب القبلي: نجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد وحفظ الصيغ وأجزاء الحزمة."))
p = Path("review/open-issues.md")
s = p.read_text()
s = s.replace("إثبات كفاية المادة السابقة للاختيار دون افتراض تمامها في رتبة حصول الاختيار.", "م9 وم11: إبطال جهة تخصيص مقارنة أو غير موجبة قبليا دون افتراض كفاية كل انتقال. ثبت بلوغ أصل موجب بالانحدار الحسن التأسيس وسريان الوجوب عند كفاية النقل المحلي وحفظ مواده. [التحقيق](prior-choice-chain.md)")
p.write_text(s)
p = Path("review/accepted-edits.md")
p.write_text(p.read_text() + f"\n## تحقيق نهاية التخصيص وسريان الايجاب القبلي\n\nأُعيد تحرير {count} فقرة وحُفظت المراسي. نجح فحص {proofs} تصريحًا. [التقرير](prior-choice-chain.md).\n")
p = Path("review/prior-choice-chain.md")
p.write_text(p.read_text() + f"\nنجح فحص {proofs} تصريحًا وتحققت مطابقة {count} فقرة معدلة في وورد.\n")
PY
  git add -- formal/BookProofs.lean formal/scope.tsv edits/approved.json edits/r2-reviewed.docx formal/verification.txt review/CONTINUATION.md review/accepted-edits.md review/open-issues.md review/prior-choice-chain.md review/prior-choice-chain-verification.txt
  git commit -m "Apply verified prior choice chain"
  if git push origin HEAD:refs/heads/main; then exit 0; fi
  echo "Concurrent main update: regenerate and recheck the complete current tree (attempt $attempt)"
done
exit 1
