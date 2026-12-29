#!/usr/bin/env python3
"""Synthetic OPC fixtures with exact archived Q8 fragments/boundaries.
No actual current Word; no remote/canonical mutation."""
import hashlib,json,re,subprocess,sys,zipfile,tempfile
from pathlib import Path
import apply_q8_historical_exact_for_D1 as h
P=Path("D2-preflight/q8-root");A=Path("D2-preflight/qabli/q8");O=Path("D2-preflight/continuity");d=O/"D1-helper-fixtures";d.mkdir(exist_ok=True)
paths={"source-body":A/"q8-archived-native-after-6FC8A069.xmlfrag","source-notes":A/"q8-archive-notes.xmlfrag","final-body":P/"post-geometry-style-patch/body.xmlfrag","final-notes":P/"post-geometry-style-patch/notes.xmlfrag"}
f=json.loads((A/"extracted/qabli7-8-q11-v2-20261229/qabli7/combined.docx.report.json").read_text())
o=next(x for x in f["fixes"] if x["anchor"]==h.LEFT);left=o["raw_before"].encode();leftlater=o["raw_after"].encode()
assert h.H(left)==h.OLD_LEFT and h.H(leftlater)==h.KNOWN_LATER_Q7_LEFT
with zipfile.ZipFile("D2-preflight/q8-render/template-main.docx") as z:
 x=z.read(h.DOC);m=re.findall(rb'<w:p\b[^>]*w14:paraId="2533AD67"[^>]*>.*?</w:p>',x,re.S)
 assert len(m)==1 and h.H(m[0])==h.OLD_RIGHT;right=m[0]
src=paths["source-body"].read_bytes();notes=paths["source-notes"].read_bytes()
ns=f'xmlns:w="{h.W}" xmlns:w14="{h.W14}" xmlns:m="{h.M}"'.encode()
prefix=b'<w:document '+ns+b'><w:body>';suffix=b'<w:p w14:paraId="00000042"><w:r><w:t>outside fixture</w:t></w:r><w:r><w:footnoteReference w:id="123"/></w:r></w:p><w:sectPr/></w:body></w:document>'
note_prefix=b'<w:footnotes '+ns+b'><w:footnote w:type="separator" w:id="-1"><w:p><w:r><w:separator/></w:r></w:p></w:footnote><w:footnote w:type="continuationSeparator" w:id="0"><w:p><w:r><w:continuationSeparator/></w:r></w:p></w:footnote>'
note_suffix=b'<w:footnote w:id="123"><w:p w14:paraId="00000043"><w:r><w:t>outside note</w:t></w:r></w:p></w:footnote></w:footnotes>'
ct=b'<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/><Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/><Override PartName="/word/footnotes.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.footnotes+xml"/></Types>'
rels=b'<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/></Relationships>'
drels=b'<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/footnotes" Target="footnotes.xml"/></Relationships>'
def fixture(name,l,s,n):
 f=d/(name+".docx")
 with zipfile.ZipFile(f,"w") as z:
  z.writestr("[Content_Types].xml",ct);z.writestr("_rels/.rels",rels);z.writestr(h.DOC,prefix+l+s+right+suffix);z.writestr(h.FOOT,note_prefix+n+note_suffix);z.writestr("word/_rels/document.xml.rels",drels)
 return f
base=fixture("exact-archival-bounds-NOT-CURRENT",left,src,notes)
badleft=fixture("later-Q7-boundary-NOT-CURRENT",leftlater,src,notes)
badbody=fixture("remapped-body-NOT-CURRENT",left,src.replace(b'w:id="8961"',b'w:id="1234"'),notes.replace(b'w:id="8961"',b'w:id="1234"'))
badnote=fixture("changed-note-NOT-CURRENT",left,src,notes.replace(b'w:id="8961"',b'w:id="1234"'))
badsty=fixture("formatted-source-NOT-CURRENT",left,src.replace(b'w:ascii="Lotus Light"',b'w:ascii="Amiri"',1),notes)
preview=Path("D2-preflight/q8-render/output/QABLI8-D1-ARCHIVE-PREVIEW-V2-NOT-CURRENT.docx")
results={}
def run(label,b,ok,bsha=None):
 out=d/(label+".review.docx");r=d/(label+".json")
 for k in (out,r):
  if k.exists():k.unlink()  # only own test fixture outputs
 cmd=[sys.executable,str(O/"apply_q8_historical_exact_for_D1.py"),"--base",str(b),"--base-sha256",bsha or h.H(b.read_bytes()),"--output",str(out),"--report",str(r)]
 for k,v in paths.items():cmd += ["--"+k,str(v)]
 proc=subprocess.run(cmd,capture_output=True,text=True)
 j=json.loads(r.read_text());assert (proc.returncode==0)==ok,(label,proc.stdout,proc.stderr)
 assert out.exists()==ok and j["output_written"]==ok,(label,j)
 results[label]={"exit":proc.returncode,"output_written":out.exists(),"status":j["status"],"error":j.get("error"),"source_observed":j.get("source_observed"),"note_guard":j.get("note_guard"),"output_sha256":j.get("output_sha256"),"inverse":j.get("raw_inverse_exact")}
run("positive",base,True)
run("later-Q7-refused",badleft,False)
run("remap-refused",badbody,False)
run("note-ID-refused",badnote,False)
run("format-refused",badsty,False)
run("caller-sha-refused",base,False,"0"*64)
run("render-preview-refused",preview,False)
(O/"D1-helper-synthetic-tests.json").write_text(json.dumps(results,ensure_ascii=False,indent=2)+"\n")
print(json.dumps({k:{z:x[z] for z in ("exit","output_written","status","error","inverse")} for k,x in results.items()},ensure_ascii=False,indent=2))
