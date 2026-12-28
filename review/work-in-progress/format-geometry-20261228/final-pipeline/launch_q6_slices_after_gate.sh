#!/usr/bin/env bash
set -euo pipefail
D=final-format-work/q6-ethics-stage
SRC="$D/13-boxless-tree-figures.docx"
# Wait for current frozen replay's actual independent structural gate;
# do not start slice work on an intermediate or held stage.
for n in $(seq 1 180); do
 if python - "$D/workflow-journal.json" <<'PY'
import json,sys,os
try:
 j=json.load(open(sys.argv[1]))
 assert j['source_sha']=='4b3ad3957209559d5f94f4ab61bdb03538b4974e9939adf8f59ae1516019d6c0'
 assert j['structural_audit']['returncode']==0 and j['final_path'].endswith('13-boxless-tree-figures.docx')
except Exception:raise SystemExit(1)
PY
 then break;fi
 if grep -q 'FAILED ' final-format-work/q6-ethics-pipeline.log; then echo 'Replay failed; visual launch held';exit 1;fi
 sleep 5
done
python - "$D/workflow-journal.json" <<'PY'
import json,sys
j=json.load(open(sys.argv[1]));assert j['structural_audit']['returncode']==0
PY
python final-format-work/audit_w53_55_rails.py "$D/01-cover.docx" "$SRC" "$D/w53-55-final-rail-audit.json" >"$D/w53-55-final-rail-audit.log" 2>&1
python final-format-work/plan_visual_fallback.py "$SRC" "$D/slice-visual-plan.json"
python final-format-work/slice_visual_audit.py "$SRC" "$D/slice-visual-plan.json" final-format-work/q6-ethics-slice-visual --workers 2 --timeout 900
