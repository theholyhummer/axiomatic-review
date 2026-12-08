#!/usr/bin/env python3
"""Governing gate for chapter 2.5 after title and objection repair."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,argparse

from repair_chapter25_governing import TITLES, MARKERS, REMOVED, targets, objection_claim, objection_head
from check_chapter25_final_gate import canonical_expected

ROOT=Path(__file__).resolve().parents[1]
DOC="word/document.xml"
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"

def txt(p):
    return "".join(t.text or "" for t in p.iter(W+"t")).strip()

def check(path=ROOT/"edits/r2-reviewed.docx",mapping_path=None,application_path=None):
    mapping=json.loads(Path(mapping_path).read_text(encoding="utf-8")) if mapping_path else None
    application=json.loads(Path(application_path).read_text(encoding="utf-8")) if application_path else None
    ts=targets()
    rows=[json.loads(x) for x in (ROOT/"data/paragraphs.jsonl").read_text(encoding="utf-8").splitlines() if x]
    source={r["index"]:r for r in rows}
    with ZipFile(path) as z:
        root=E.fromstring(z.read(DOC))
    by={p.get(W14+"paraId"):p for p in root.iter(W+"p") if p.get(W14+"paraId")}

    for n,item in ts.items():
        pid=item["para_id"]
        assert pid in by,(n,pid)
        expected=canonical_expected(item["text"],mapping,application,source[n]["id"])
        assert txt(by[pid])==expected,(n,pid,txt(by[pid])[:180],expected[:180])

    for n,title in TITLES.items():
        pid=source[n]["para_id"]
        expected_title=canonical_expected(title,mapping,application,source[n]["id"])
        assert txt(by[pid])==expected_title,(n,expected_title,txt(by[pid]))

    objection_answers=[]
    counts={k:0 for k in MARKERS}
    for n,item in ts.items():
        if item["kind"]!="chapter25_objection_material_reply":
            continue
        original=(source[n].get("text") or "").strip()
        head=objection_head(original)
        claim=objection_claim(head)
        current=txt(by[item["para_id"]])
        assert current.startswith(head),(n,head,current[:180])
        assert "الجواب:" in current,(n,current[:180])
        answer=current.split("الجواب:",1)[1]
        assert claim in answer,(n,claim,answer[:220])
        k=next(k for lo,hi,k in [
          (12896,13391,1),(13392,13799,2),(13800,14206,3),
          (14207,14497,4),(14498,14954,5),(14955,15424,6)] if lo<=n<=hi)
        assert MARKERS[k] in answer,(n,MARKERS[k],answer[-220:])
        counts[k]+=1
        objection_answers.append(answer)

    assert len(objection_answers)==307,len(objection_answers)
    assert len(set(objection_answers))==307,"objection answer bodies must be material-specific"
    assert counts=={1:68,2:66,3:66,4:12,5:14,6:81},counts

    removed_ids={r["para_id"] for r in rows if REMOVED[0]<=r.get("index",0)<=REMOVED[1]}
    still=[pid for pid in removed_ids if pid in by]
    assert not still,still[:20]
    assert len(removed_ids)==304,len(removed_ids)

    new_title="الباب الثاني ونصف — تناقضات حزم العلية المقيدة"
    assert new_title in (ROOT/"scripts/apply_front_index.py").read_text(encoding="utf-8")
    assert new_title in (ROOT/"scripts/apply_running_heads.py").read_text(encoding="utf-8")
    assert "«تناقضات حزم العلية المقيدة»" in (ROOT/"review/title-edition.md").read_text(encoding="utf-8")

    report={
      "status":"verified",
      "titles":len(TITLES),
      "objections":len(objection_answers),
      "objections_by_paradox":counts,
      "unique_answer_bodies":len(set(objection_answers)),
      "removed_wrong_context_paragraphs":len(removed_ids),
      "title_generators_aligned":True,
    }
    (ROOT/"review/chapter25-governing-repair-verification.json").write_text(
      json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("Verified chapter 2.5 governing repair:",json.dumps(report,ensure_ascii=False))

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("docx",nargs="?",type=Path,default=ROOT/"edits/r2-reviewed.docx")
    ap.add_argument("--mapping",type=Path)
    ap.add_argument("--application-report",type=Path)
    args=ap.parse_args()
    check(args.docx,args.mapping,args.application_report)
