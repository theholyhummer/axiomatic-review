#!/usr/bin/env python3
"""Inventory paragraph IDs explicitly cited next to Lean declarations.

This is a discovery report only.  It does not promote comment citations into
formal/scope.tsv and does not count them as semantic verification.
"""
from pathlib import Path
import csv,json,re

ROOT=Path(__file__).resolve().parents[1]
FORMAL=ROOT/"formal"
DATA=ROOT/"data/paragraphs.jsonl"
PROOF=ROOT/"review/proof-steps.tsv"
SCOPE=ROOT/"formal/scope.tsv"
OUT=ROOT/"review/formal-comment-anchor-inventory.json"

paragraphs=[json.loads(x) for x in DATA.read_text(encoding="utf-8").splitlines() if x.strip()]
by_pid={x["para_id"]:x["id"] for x in paragraphs}
proof=[]
with PROOF.open(encoding="utf-8") as f:
    proof=list(csv.DictReader(f,delimiter="\t"))
proof_loc={x["original_anchor"] for x in proof}
proof_pid={next((p["para_id"] for p in paragraphs if p["id"]==loc),None):loc for loc in proof_loc}
proof_pid={k:v for k,v in proof_pid.items() if k}
mapped=set()
with SCOPE.open(encoding="utf-8") as f:
    next(f,None)
    for line in f:
        c=line.rstrip("\n").split("\t")
        if len(c)>1:mapped.update(c[1].split())

decl_re=re.compile(r"^\s*(?:theorem|lemma|def|abbrev|inductive|structure)\s+([A-Za-z0-9_'.]+)")
pid_re=re.compile(r"(?<![0-9A-F])([0-9A-F]{8})(?![0-9A-F])")
records=[]
for path in sorted(FORMAL.glob("*.lean")):
    lines=path.read_text(encoding="utf-8").splitlines()
    comment=[]
    block=False
    for n,line in enumerate(lines,1):
        stripped=line.strip()
        if stripped.startswith("/-"):
            block=True
            comment.append(line)
            if "-/" in stripped[2:]:block=False
            continue
        if block:
            comment.append(line)
            if "-/" in line:block=False
            continue
        if stripped.startswith("--"):
            comment.append(line)
            continue
        m=decl_re.match(line)
        if m:
            pids=[]
            for cl in comment[-20:]:
                pids.extend(pid_re.findall(cl))
            pids=list(dict.fromkeys(x for x in pids if x in by_pid))
            if pids:
                records.append({"file":str(path.relative_to(ROOT)),"line":n,"declaration":m.group(1),
                                "paragraph_ids":pids,
                                "proof_step_ids":[x for x in pids if x in proof_pid]})
            comment=[]
        elif stripped:
            if len(comment)>20:comment=comment[-20:]
            # retain comment over attributes/opening namespace lines but not code
            if not stripped.startswith(("@","namespace ","end ","open ","variable ","section ","private ")):
                comment=[]

comment_pids={p for r in records for p in r["proof_step_ids"]}
unmapped_proof={p for p in proof_pid if p not in mapped}
comment_unmapped=sorted(comment_pids & unmapped_proof)
still_unseen=sorted(unmapped_proof-comment_pids)
report={
 "declarations_with_known_paragraph_comments":len(records),
 "proof_step_paragraphs":len(proof_pid),
 "formal_scope_mapped_proof_step_paragraphs":len(set(proof_pid)&mapped),
 "unmapped_proof_step_paragraphs":len(unmapped_proof),
 "unmapped_but_explicitly_cited_by_lean_comment":len(comment_unmapped),
 "unmapped_and_not_seen_in_near_declaration_comments":len(still_unseen),
 "comment_candidates":[{"para_id":p,"locator":proof_pid[p],
                        "declarations":[{"file":r["file"],"line":r["line"],"declaration":r["declaration"]}
                                        for r in records if p in r["proof_step_ids"]]}
                       for p in comment_unmapped],
 "unseen":[{"para_id":p,"locator":proof_pid[p]} for p in still_unseen],
}
OUT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:v for k,v in report.items() if isinstance(v,int)},ensure_ascii=False))
