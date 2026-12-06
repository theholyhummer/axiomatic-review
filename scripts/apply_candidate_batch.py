#!/usr/bin/env python3
"""Apply an anchored proof-revision candidate batch to the current reviewed Word file."""
from copy import deepcopy, copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
import argparse, hashlib, json, os, re

from apply_verified_edits import source_paragraphs

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx"
REVIEWED=ROOT/"edits/r2-reviewed.docx"
LEDGER=ROOT/"edits/approved.json"
DIGEST="326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
DOC="word/document.xml"
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"

def norm(s): return re.sub(r"\s+","",s)
def text_of(p): return "".join(t.text or "" for t in p.iter(W+"t"))
def decode(data): return ET.fromstring(b"<t>"+data+b"</t>").text or ""

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--candidates",required=True)
    ap.add_argument("--dependent-review",required=True)
    ap.add_argument("--inference-effect",required=True)
    ap.add_argument("--verification",required=True)
    ap.add_argument("--evidence",action="append",default=[])
    args=ap.parse_args()
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    candidates=json.loads((ROOT/args.candidates).read_text(encoding="utf-8"))
    ledger=json.loads(LEDGER.read_text(encoding="utf-8"))
    ids={x["para_id"] for x in candidates}; assert len(ids)==len(candidates)
    with ZipFile(SOURCE) as z: raw=z.read(DOC)
    with ZipFile(REVIEWED) as z: old=z.read(DOC)
    anchors=source_paragraphs(raw,ids); current=source_paragraphs(old,ids)
    assert anchors.keys()==ids and current.keys()==ids
    rawroot=ET.fromstring(raw); oldroot=ET.fromstring(old)
    rawparas={p.attrib[W14+"paraId"]:p for p in rawroot.iter(W+"p") if W14+"paraId" in p.attrib}
    oldparas={p.attrib[W14+"paraId"]:p for p in oldroot.iter(W+"p") if W14+"paraId" in p.attrib}
    by_id={x["para_id"]:deepcopy(x) for x in ledger}; assert len(by_id)==len(ledger)
    replacements={}; changes=[]; records=[]; active_ids=set(); already_ids=set()
    for c in candidates:
        pid=c["para_id"]; src=anchors[pid]; cur=current[pid]
        assert c["locator"]==f"document:{src.ordinal:05d}"
        assert not list(rawparas[pid].iter(M+"oMath")),pid
        assert not list(rawparas[pid].iter(W+"fldChar")),pid
        srcvals=[decode(raw[a:b]) for a,b in src.runs]
        assert norm("".join(srcvals))==norm(c["source_text"]),(pid,"source mismatch")
        curvals=[decode(old[a:b]) for a,b in cur.runs]
        curtext="".join(curvals); new=c["new_text"]
        if norm(curtext)==norm(new):
            already_ids.add(pid); records.append({"locator":c["locator"],"para_id":pid,"status":"already_current"})
            continue
        assert norm(curtext)==norm(c["prior_review_text"]),(pid,"current mismatch",curtext)
        active_ids.add(pid)
        nonempty=[i for i,x in enumerate(srcvals) if x]; assert nonempty,pid
        first=nonempty[0]
        entry=deepcopy(by_id.get(pid,{}))
        if entry: assert "remove_paragraph_sha256" not in entry,pid
        runs=[{"run":i+1,"old":x,"new":new if i==first else ""} for i,x in enumerate(srcvals)
              if x and x!=(new if i==first else "")]
        assert runs,pid
        entry.update({
          "locator":c["locator"],"para_id":pid,"status":"approved","kind":"proof_revision",
          "runs":runs,
          "evidence":list(dict.fromkeys([*(entry.get("evidence") or []),c["locator"],*args.evidence,args.dependent_review])),
          "inference_effect":args.inference_effect,
          "dependent_review":args.dependent_review,
        })
        replacements[pid]=entry
        curfirst=next((i for i,x in enumerate(curvals) if x),None); assert curfirst is not None
        for i,(a,b) in enumerate(cur.runs):
            target=new if i==curfirst else ""
            if curvals[i]!=target: changes.append((a,b,escape(target).encode()))
        records.append({"locator":c["locator"],"para_id":pid,"status":"changed"})
    newledger=[replacements.pop(x["para_id"],x) for x in ledger]+list(replacements.values())
    if not active_ids:
        report={"candidates":args.candidates,"dependent_review":args.dependent_review,"changed":0,
                "already_current":len(already_ids),"records":records}
        (ROOT/args.verification).write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
        print("Verified candidate batch: 0 paragraphs changed;",len(already_ids),"already current")
        return
    out=[]; cursor=0
    for a,b,repl in sorted(changes):
        assert a>=cursor; out.extend((old[cursor:a],repl)); cursor=b
    newraw=b"".join([*out,old[cursor:]])
    newroot=ET.fromstring(newraw)
    def paragraphs(root):
        return [(p.attrib[W14+"paraId"],ET.tostring(p,encoding="utf-8")) for p in root.iter(W+"p") if W14+"paraId" in p.attrib]
    pa,pb=paragraphs(oldroot),paragraphs(newroot)
    assert [x for x,_ in pa]==[x for x,_ in pb]
    changed={i for (i,a),(j,b) in zip(pa,pb) if a!=b}; assert changed==active_ids,(changed^active_ids)
    assert [ET.tostring(x) for x in oldroot.iter(M+"oMath")]==[ET.tostring(x) for x in newroot.iter(M+"oMath")]
    np={p.attrib[W14+"paraId"]:p for p in newroot.iter(W+"p") if W14+"paraId" in p.attrib}
    for c in candidates: assert text_of(np[c["para_id"]])==c["new_text"],c["locator"]
    tmp=REVIEWED.with_suffix(".candidate-batch.tmp")
    with ZipFile(REVIEWED) as zin,ZipFile(tmp,"w") as zout:
        zout.comment=zin.comment
        for member in zin.infolist():
            zout.writestr(copy(member),newraw if member.filename==DOC else zin.read(member))
    with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        assert all(a.read(n)==b.read(n) for n in a.namelist() if n!=DOC)
    LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    os.replace(tmp,REVIEWED)
    report={"candidates":args.candidates,"dependent_review":args.dependent_review,"changed":len(changed),
            "already_current":len(already_ids),"records":records}
    (ROOT/args.verification).write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("Verified candidate batch:",len(changed),"paragraphs")

if __name__=="__main__": main()
