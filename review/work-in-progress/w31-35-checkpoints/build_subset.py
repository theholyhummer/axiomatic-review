#!/usr/bin/env python3
import json,hashlib,html,re,zipfile,copy,sys
from pathlib import Path
from xml.sax.saxutils import escape
from xml.etree import ElementTree as E
base=Path(sys.argv[1]); D=Path(sys.argv[2]); M=json.loads((D/'drafts.json').read_text())
def sha(v):return hashlib.sha256(v).hexdigest()
assert sha(base.read_bytes())==M['base_sha256']
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}";A="{http://schemas.microsoft.com/office/word/2010/wordml}paraId"
rows=M['rows'];wanted={x['anchor'] for x in rows}|{a for x in rows for a in x.get('sources',[])}
def rawslots(p):
 ts=list(re.finditer(rb'<w:t\b[^<>]*?/>|(?P<open><w:t\b[^<>]*>)(?P<text>.*?)</w:t>',p,re.S))
 return ts,[html.unescape(t['text'].decode()) if t['text'] is not None else '' for t in ts]
def plain(p):return ''.join(rawslots(p)[1])
with zipfile.ZipFile(base) as z:
 orig=z.read('word/document.xml');raw=orig
 P={}
 for m in re.finditer(rb'<w:p\b[^>]*w14:paraId="([A-F0-9]+)"[^>]*>.*?</w:p>',raw,re.S):
  a=m[1].decode()
  if a in wanted:assert a not in P;P[a]=m.group()
 assert set(P)==wanted,wanted-set(P)
 locks={a:{"text":plain(p),"sha256":sha(plain(p).encode())} for a,p in P.items()}
 edits=[]
 for r in rows:
  a=r['anchor'];old=P[a]
  assert not any(x in old for x in (b'footnoteReference',b':oMath',b'<w:hyperlink',b'<w:drawing')),a
  ts,vals=rawslots(old);newvals=vals[:];idx=[i for i,v in enumerate(vals) if v]
  if len(idx)==1:newvals[idx[0]]=r['new']
  elif len(idx)==2 and vals[idx[0]]=="الجواب:" and r['new'].startswith("الجواب:"):
   newvals[idx[1]]=r['new'][len("الجواب:"):]
  else:raise ValueError((a,vals))
  new=old
  for t,v in reversed(list(zip(ts,newvals))):
   if t['text'] is None:assert not v;continue
   new=new[:t.start('text')]+escape(v).encode()+new[t.end('text'):]
  assert plain(new)==r['new'];assert raw.count(old)==1
  if old!=new:
   raw=raw.replace(old,new,1);edits.append({'anchor':a,'kind':'paragraph','old':old.decode(),'new':new.decode(),'old_sha256':sha(old),'new_sha256':sha(new)})
  r.update(old=plain(old),old_sha256=sha(plain(old).encode()),new_sha256=sha(r['new'].encode()),old_slots=vals,new_slots=newvals)
 inv=raw
 for e in reversed(edits):
  n=e['new'].encode();o=e['old'].encode();assert inv.count(n)==1
  inv=inv.replace(n,o,1)
 assert inv==orig
 out=D/'native-pilot.docx'
 with zipfile.ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),raw if i.filename=='word/document.xml' else z.read(i.filename))
 with zipfile.ZipFile(out) as w:assert all(w.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml')
 report={'format':'anchored_raw_ooxml_reversible_v1','base_sha256':M['base_sha256'],'candidate_sha256':sha(out.read_bytes()),'base_xml_sha256':sha(orig),'candidate_xml_sha256':sha(raw),'part':'word/document.xml','anchors':len(rows),'edits':edits,'inverse_exact':True,'all_other_parts_exact':True,'geometry':'Existing native pPr/rPr/cells/borders unchanged; replies not scope-bearing proof rows'}
 (D/'patch.json').write_text(json.dumps(report,ensure_ascii=False,separators=(',',':')))
 (D/'exact-manifest.json').write_text(json.dumps({**M,'source_locks':locks,'rows':rows},ensure_ascii=False,separators=(',',':')))
 def mini(name,k):
  root=E.Element(W+'document');body=E.SubElement(root,W+'body')
  for r in rows:
   p=E.SubElement(body,W+'p',{A:r['anchor']});E.SubElement(E.SubElement(p,W+'r'),W+'t').text=r[k]
  with zipfile.ZipFile(D/name,'w',zipfile.ZIP_DEFLATED) as w:w.writestr('word/document.xml',E.tostring(root))
 mini('first.docx','first');mini('second.docx','second');mini('old.docx','old')
 print(json.dumps({k:v for k,v in report.items() if k!='edits'},ensure_ascii=False),flush=True)

