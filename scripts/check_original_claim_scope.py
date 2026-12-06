#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import json,re,sys
ROOT=Path(__file__).resolve().parents[1]
DOC="word/document.xml";W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}";W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
def norm(s):return re.sub(r"\s+","",s)
def text(p):return "".join(x.text or "" for x in p.iter(W+"t"))
def main(path):
 data=json.loads((ROOT/"review/proposition-original-claim-restoration.json").read_text(encoding="utf-8"))
 with ZipFile(path) as z:root=ET.fromstring(z.read(DOC))
 by={p.get(W14+"paraId"):p for p in root.iter(W+"p") if p.get(W14+"paraId")}
 bad=[]
 for r in data["records"]:
  got=text(by[r["para_id"]])
  if norm(got)!=norm(r["target_text"]):bad.append((r["locator"],r["para_id"],got,r["target_text"]))
 assert not bad,bad[:5]
 print(f"Verified original claim scope lock: {len(data['records'])} unrestricted proposition anchors exact.")
if __name__=="__main__":main(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"edits/r2-reviewed.docx")
