#!/usr/bin/env python3
"""Governing gate for chapter 2.5 after title and objection repair."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,argparse,re

from repair_chapter25_governing import TITLES, targets, objection_head, objection_claim, removed_index
from check_chapter25_final_gate import canonical_expected
from remove_ai_prose_patterns import direct_style_cleanup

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
        expected=direct_style_cleanup(
            canonical_expected(item["text"],mapping,application,pid)
        )
        assert txt(by[pid])==expected,(n,pid,txt(by[pid])[:180],expected[:180])

    for n,title in TITLES.items():
        pid=source[n]["para_id"]
        expected_title=direct_style_cleanup(
            canonical_expected(title,mapping,application,pid)
        )
        assert txt(by[pid])==expected_title,(n,expected_title,txt(by[pid]))

    objection_answers=[]
    counts={k:0 for k in range(1,7)}
    for n,item in ts.items():
        if item["kind"]!="chapter25_objection_material_reply":
            continue
        original=(source[n].get("text") or "").strip()
        head=direct_style_cleanup(objection_head(original))
        current=txt(by[item["para_id"]])
        assert current.startswith(head),(n,head,current[:180])
        assert "الجواب:" in current,(n,current[:180])
        answer=current.split("الجواب:",1)[1]
        k=next(k for lo,hi,k in [
          (12896,13391,1),(13392,13799,2),(13800,14206,3),
          (14207,14497,4),(14498,14954,5),(14955,15424,6)] if lo<=n<=hi)
        counts[k]+=1
        objection_answers.append(answer)

    assert len(objection_answers)==220,len(objection_answers)
    assert len(set(objection_answers))==220,"objection answer bodies must be material-specific"
    assert counts=={1:57,2:62,3:10,4:12,5:14,6:65},counts

    # Semantic objection identity must also be unique; textual decoration cannot hide duplicates.
    claims_by_paradox={k:[] for k in range(1,7)}
    for n,item in ts.items():
        if item["kind"]!="chapter25_objection_material_reply":
            continue
        k=next(k for lo,hi,k in [
          (12896,13391,1),(13392,13799,2),(13800,14206,3),
          (14207,14497,4),(14498,14954,5),(14955,15424,6)] if lo<=n<=hi)
        claims_by_paradox[k].append(objection_claim(objection_head(source[n]["text"])))
    for k,claims in claims_by_paradox.items():
        assert len(claims)==len(set(claims)),("duplicate objection claims in paradox",k,len(claims),len(set(claims)))

    # Repeated answer sentences expose templating even when the objection prefix differs.
    from collections import Counter
    sentences=Counter()
    for answer in objection_answers:
        for sentence in re.split(r"(?<=[.؟؛])\s+",answer):
            sentence=sentence.strip()
            if len(sentence)>=45:
                sentences[sentence]+=1
    repeated=[(n,t) for t,n in sentences.items() if n>4]
    assert not repeated,sorted(repeated,reverse=True)[:20]

    # Chapter-three prose is a mandatory gate as well as a logical gate.
    chapter_text=[]
    for n,row in source.items():
        if not (12848<=n<=15424) or removed_index(n):
            continue
        pid=row["para_id"]
        if pid in by:
            chapter_text.append((n,pid,txt(by[pid])))
    formulaic=re.compile(r"(?<!\w)(?:فثبت(?:ت)?|فلزم(?:ت)?|فيلزم|فينتج(?:\s+ان)?|فيترتب)(?=\s|[،,:؛.)])")
    balanced=re.compile(r"(?<!\w)(?:يثبت|تثبت)\b[^.؟!\n]{0,180}?\b(?:ولا|فلا|لكن\s+لا|ولكن\s+لا)\s+(?:يثبت|تثبت)\b")
    style_hits=[]
    for n,pid,t in chapter_text:
        fm=[m.group(0) for m in formulaic.finditer(t)]
        bm=[m.group(0) for m in balanced.finditer(t)]
        if fm or bm:
            style_hits.append({"index":n,"para_id":pid,"formulaic":fm,"balanced_proof_negation":bm,"text":t})
    assert not style_hits,style_hits[:20]

    removed_ids={r["para_id"] for r in rows if removed_index(r.get("index",0))}
    still=[pid for pid in removed_ids if pid in by]
    assert not still,still[:20]
    assert len(removed_ids)==617,len(removed_ids)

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
      "formulaic_proof_conclusion_hits":0,
      "balanced_proof_negation_hits":0,
      "chapter_three_prose_gate":True,
      "removed_wrong_context_and_duplicate_paragraphs":len(removed_ids),
      "semantic_objection_claims_by_paradox":{k:len(set(v)) for k,v in claims_by_paradox.items()},
      "repeated_answer_sentences_over_four":0,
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
