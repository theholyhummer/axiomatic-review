#!/usr/bin/env python3
"""Make exact local detector inputs, skipping every already checked 012 text except sixth t16."""
import argparse,hashlib,json,zipfile
from pathlib import Path
from xml.etree import ElementTree as E
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def write(rows,side,p):
    root=E.Element(W+"document");body=E.SubElement(root,W+"body")
    for r in rows:
        t=r[side];a=r["anchor"];q=E.SubElement(body,W+"p",{W14+"paraId":a})
        E.SubElement(E.SubElement(q,W+"r"),W+"t").text=t
    with zipfile.ZipFile(p,"w",zipfile.ZIP_DEFLATED) as z:z.writestr("word/document.xml",E.tostring(root))
def main():
    a=argparse.ArgumentParser();a.add_argument("--manifest",required=True);a.add_argument("--out-dir",required=True);a.add_argument("--anchors");x=a.parse_args()
    R=json.loads(Path(x.manifest).read_text())["rows"];D=Path(x.out_dir);D.mkdir(parents=True,exist_ok=True)
    if x.anchors:
        ids=set(Path(x.anchors).read_text().split());R=[r for r in R if r["anchor"] in ids]
    fresh=[r for r in R if r.get("batch")!="012"]
    third=[r for r in fresh if r["new"] not in (r["first"],r["second"])]
    preludes=[r for r in fresh if r.get("prelude")]
    sixth=[r for r in R if r["anchor"]=="5FEC0FAB"]
    outputs=[]
    def make(rows,side,name):
        if not rows:return
        write(rows,side,D/name);outputs.append({"file":name,"anchors":[r["anchor"] for r in rows],"hashes":{r["anchor"]:sha(r[side]) for r in rows}})
    make(fresh,"first","fresh-first.docx");make(fresh,"second","fresh-second.docx")
    make(third,"new","fresh-selected-revision.docx")
    make(preludes,"old","prelude-before-if-not-exact-reused.docx")
    make(sixth,"new","t16-sixth.docx")
    # Both pinned detectors: fresh-second CURRENT plus fresh-first BASE; one pair per distinct text.
    # Run selected-revision alone; old prelude only if not previously exact checked; sixth alone.
    # 012 first/second/selected proof-step hashes already verified in archived exact reports,
    # so do not include them in any new batch. Validate each report by text SHA, not docx hash.
    (D/"input-manifest.json").write_text(json.dumps(outputs,ensure_ascii=False,indent=2))
    print(json.dumps({"paired":len(fresh),"selected_revision":len(third),"old_prelude":len(preludes),"t16_sixth":len(sixth)},ensure_ascii=False))
if __name__=="__main__":main()
