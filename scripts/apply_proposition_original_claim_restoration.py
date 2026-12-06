#!/usr/bin/env python3
"""Restore full original proposition claims without discarding proof diagnostics kept outside the manuscript."""
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
import hashlib,json,os,re

from apply_verified_edits import source_paragraphs

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx"
REVIEWED=ROOT/"edits/r2-reviewed.docx"
LEDGER=ROOT/"edits/approved.json"
MANIFEST=ROOT/"review/proposition-original-claim-restoration.json"
REPORT=ROOT/"review/proposition-original-claim-restoration-verification.json"
DIGEST="326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
DOC="word/document.xml"
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"

def norm(s): return re.sub(r"\s+","",s)
def decode(data): return ET.fromstring(b"<t>"+data+b"</t>").text or ""
def ptext(p): return "".join(t.text or "" for t in p.iter(W+"t"))

def main():
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    data=json.loads(MANIFEST.read_text(encoding="utf-8"))
    recs=data["records"]; ids={x["para_id"] for x in recs}; assert len(ids)==len(recs) and len(recs)>=1
    ledger=json.loads(LEDGER.read_text(encoding="utf-8"))
    with ZipFile(SOURCE) as z: srcraw=z.read(DOC)
    with ZipFile(REVIEWED) as z: old=z.read(DOC)
    src=source_paragraphs(srcraw,ids); cur=source_paragraphs(old,ids)
    assert src.keys()==ids and cur.keys()==ids
    srcroot=ET.fromstring(srcraw); oldroot=ET.fromstring(old)
    srcp={p.get(W14+"paraId"):p for p in srcroot.iter(W+"p") if p.get(W14+"paraId")}
    oldp={p.get(W14+"paraId"):p for p in oldroot.iter(W+"p") if p.get(W14+"paraId")}
    byid={x["para_id"]:deepcopy(x) for x in ledger}
    changes=[]; replacements={}; changed=[]; already=[]
    for r in recs:
        pid=r["para_id"]; a=src[pid]; c=cur[pid]; target=r["target_text"]
        assert r["locator"]==f"document:{a.ordinal:05d}",(pid,r["locator"],a.ordinal)
        assert not list(srcp[pid].iter(M+"oMath")),pid
        assert not list(srcp[pid].iter(W+"fldChar")),pid
        srcvals=[decode(srcraw[x:y]) for x,y in a.runs]
        curvals=[decode(old[x:y]) for x,y in c.runs]
        if r["basis"].startswith("canonical-source"):
            assert norm("".join(srcvals))==norm(target),(pid,"canonical target drift")
        if norm("".join(curvals))==norm(target):
            already.append(pid)
        else:
            first=next(i for i,v in enumerate(curvals) if v)
            for i,(x,y) in enumerate(c.runs):
                val=target if i==first else ""
                if curvals[i]!=val: changes.append((x,y,escape(val).encode("utf-8")))
            changed.append(pid)
        sfirst=next(i for i,v in enumerate(srcvals) if v)
        runs=[{"run":i+1,"old":v,"new":target if i==sfirst else ""} for i,v in enumerate(srcvals)
              if v and v!=(target if i==sfirst else "")]
        entry=deepcopy(byid.get(pid,{}))
        entry.update({
          "locator":r["locator"],"para_id":pid,"status":"approved",
          "kind":"original_claim_scope_restoration",
          "runs":runs,
          "evidence":list(dict.fromkeys([*(entry.get("evidence") or []),r["locator"],
                    "review/scope-diagnostics-relocated.md","review/proposition-original-claim-restoration.json"])),
          "inference_effect":"حفظ منطوق الدعوى وعمومها ونقل تشخيص قصور البرهان خارج المتن دون استبدال المطلوب بنتيجة اخص",
          "dependent_review":"review/proposition-original-claim-restoration.md",
          "formatting_policy":entry.get("formatting_policy","regular-proof-prose-v1")
        })
        replacements[pid]=entry
    if changes:
        parts=[];pos=0
        for x,y,v in sorted(changes):
            assert x>=pos;parts.extend((old[pos:x],v));pos=y
        newraw=b"".join([*parts,old[pos:]])
    else:newraw=old
    newroot=ET.fromstring(newraw)
    np={p.get(W14+"paraId"):p for p in newroot.iter(W+"p") if p.get(W14+"paraId")}
    for r in recs: assert norm(ptext(np[r["para_id"]]))==norm(r["target_text"]),r["para_id"]
    assert [p.get(W14+"paraId") for p in oldroot.iter(W+"p") if p.get(W14+"paraId")]==[p.get(W14+"paraId") for p in newroot.iter(W+"p") if p.get(W14+"paraId")]
    assert [ET.tostring(x) for x in oldroot.iter(M+"oMath")]==[ET.tostring(x) for x in newroot.iter(M+"oMath")]
    out=[replacements.pop(x["para_id"],x) for x in ledger]+list(replacements.values())
    LEDGER.write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    if changes:
        tmp=REVIEWED.with_suffix(".claim-restore.tmp")
        with ZipFile(REVIEWED) as zin,ZipFile(tmp,"w") as zout:
            zout.comment=zin.comment
            for member in zin.infolist():zout.writestr(copy(member),newraw if member.filename==DOC else zin.read(member.filename))
        with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(n)==b.read(n) for n in a.namelist() if n!=DOC)
        os.replace(tmp,REVIEWED)
    report={"records":len(recs),"changed":len(changed),"already_current":len(already),"changed_ids":changed,"status":"verified"}
    REPORT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("Verified original proposition claim restoration:",json.dumps(report,ensure_ascii=False))

if __name__=="__main__":main()
