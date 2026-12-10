# final-main verification trigger after report sync
# root-closure final audit trigger 2026-12-07
#!/usr/bin/env python3
# final repaired-state verification after 44 strict closures
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parents[1]
p=ROOT/"review/all-connections-strict-status.json"
if not p.exists():
    raise SystemExit("missing strict status")
j=json.loads(p.read_text(encoding="utf-8"))
rows=j.get("rows",[])
if len(rows)!=47:
    raise SystemExit(f"expected 47 connection scopes got {len(rows)}")
allowed={"positive_closed","positive_core_coverage_incomplete","blocked_or_dependency_open"}
bad=[r for r in rows if r.get("status") not in allowed]
if bad:
    print(json.dumps(bad,ensure_ascii=False,indent=2))
    raise SystemExit("unclassified connection scopes remain")
for r in rows:
    st=r["status"]
    if st.startswith("positive") and not r.get("positive_evidence"):
        raise SystemExit(f"positive scope without evidence {r['connection']}")
    if st=="blocked_or_dependency_open" and not r.get("blockers"):
        raise SystemExit(f"blocked scope without blocker {r['connection']}")
required=[
 ROOT/"review/q7-family-strict-status.md",
 ROOT/"review/q5-root-blocker-strict-reaudit.md",
 ROOT/"review/all-connections-comprehensive-audit-verification.json",
 ROOT/"review/all-connections-dependency-inventory.json",
 ROOT/"review/q5-connection-dependency-trace.json",
]
missing=[str(x.relative_to(ROOT)) for x in required if not x.exists()]
if missing:
    raise SystemExit("missing strict audit files: "+", ".join(missing))
summary={
 "connections":len(rows),
 "positive_closed":sum(r["status"]=="positive_closed" for r in rows),
 "positive_core_coverage_incomplete":sum(r["status"]=="positive_core_coverage_incomplete" for r in rows),
 "blocked_or_dependency_open":sum(r["status"]=="blocked_or_dependency_open" for r in rows),
 "unclassified":len(bad),
}
print(json.dumps(summary,ensure_ascii=False))

# final verification trigger after synchronized repairs

# final strict audit after title and obligation guidance cleanup 9398d363
