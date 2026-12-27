#!/usr/bin/env python3
import json, re, zipfile, hashlib, html, copy, sys, importlib.util
from pathlib import Path
from xml.sax.saxutils import escape
from xml.etree import ElementTree as E
sys.dont_write_bytecode=True
ROOT=Path('bookproofs-current-recovery/native-v4')
BASE=Path('centralized-w27-28/w27-28-selected-81-style-v3-pilot.docx')
spec=importlib.util.spec_from_file_location('h','centralized-w27-28/apply-replay-012-019-v2.py');H=importlib.util.module_from_spec(spec);spec.loader.exec_module(H)
sha=H.sha
M=json.loads((ROOT/'selected-drafts.json').read_text())
assert sha(BASE.read_bytes())==M['base_sha256']
R=M['rows']; ids={r['anchor'] for r in R};assert len(R)==len(ids)==44
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}";W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
with zipfile.ZipFile(BASE) as z:
 before=z.read('word/document.xml'); raw=before
 # Preindex only scoped anchors/source locks; refuse duplicates
 wanted=ids|set(M['missing_models'])|{a for r in R for a in r.get('sources',[])}
 P={}
 for p in re.finditer(rb'<w:p\b[^>]*w14:paraId="([A-F0-9]+)"[^>]*>.*?</w:p>',raw,re.S):
  a=p[1].decode()
  if a in wanted:
   assert a not in P,a
   P[a]=p.group()
 assert set(P)==wanted,(wanted-set(P))
 def slots(p):
  ts=list(re.finditer(rb'<w:t\b[^<>]*?/>|(?P<open><w:t\b[^<>]*>)(?P<text>.*?)</w:t>',p,re.S))
  vals=[html.unescape(t['text'].decode()) if t['text'] is not None else '' for t in ts]
  return ts,vals
 def plain(p):return ''.join(slots(p)[1])
 oldlocks={a:{"text":plain(p),"sha256":sha(plain(p).encode())} for a,p in P.items()}
 edits=[];checks=[]
 for r in R:
  a=r['anchor']; old=P[a];ts,vals=slots(old); newtext=r['new']
  assert not any(tok in old for tok in (b'footnoteReference',b':oMath',b'<w:hyperlink',b'<w:drawing')),a
  newvals=vals[:];real=[i for i,v in enumerate(vals) if v]
  if len(real)==1:newvals[real[0]]=newtext
  elif len(real)==2 and vals[real[0]]=='الجواب:':
   assert newtext.startswith('الجواب:');newvals[real[1]]=newtext[len('الجواب:'):]
  else:raise ValueError((a,vals))
  assert ''.join(newvals)==newtext
  r.update(old=plain(old),old_slots=vals,new_slots=newvals,old_sha256=sha(plain(old).encode()),new_sha256=sha(newtext.encode()))
  n=old
  for t,v in reversed(list(zip(ts,newvals))):
   if t['text'] is None:assert v=='';continue
   n=n[:t.start('text')]+escape(v).encode()+n[t.end('text'):]
  assert plain(n)==newtext
  assert raw.count(old)==1
  if n!=old:edits.append((a,'paragraph',old,n));raw=raw.replace(old,n,1)
 # Native table rails rebuilt within exact existing rows only.
 for batch in ("023","025","026"):
  group=[r for r in R if r['batch']==batch and r.get('geometry')]
  priorrows={r['anchor']:H.scope_row(raw,r['anchor'])[2] for r in group}
  outer=H.cells(priorrows[group[0]['anchor']])[0].group()
  mark=re.search(rb'<w:bottom w:val="single"[^>]*/>',outer).group()
  inners=[H.cells(row)[1].group() for row in priorrows.values() if len(H.cells(row))>=3]
  for r in group:
   a=r['anchor'];g=r['geometry'];old=priorrows[a]; cs=H.cells(old); oldd=H.rail_depth(old,a)
   # Existing table's grid total preserved by previous rail count + colspan body.
   m=re.search(rb'<w:gridSpan w:val="(\d+)"/>',cs[-1].group())
   total=oldd+(int(m[1]) if m else 1)
   d=g['depth'];assert 0<=d<total,(a,total,d)
   start=g['assumptionStart'];parts=[]
   if d>=1:parts.append(H.marker(outer,start and d==1,mark))
   if d==2:
    assert inners
    parts.append(H.marker(inners[0],start,mark))
   body=H.span(cs[-1].group(),total-d,10466-240*d)
   body=H.marker(body,start,mark);parts.append(body)
   n=old[:cs[0].start()]+b''.join(parts)+old[cs[-1].end():]
   assert H.rail_depth(n,a)==d
   assert [b'<w:bottom w:val="single"' in c.group() for c in H.cells(n)]==[start and i==d-1 for i in range(d)]+[start],a
   assert raw.count(old)==1
   if old!=n:edits.append((a,'geometry',old,n));raw=raw.replace(old,n,1)
   checks.append(dict(anchor=a,old_depth=oldd,depth=d,branch=g.get('branch'),assumptionStart=start,discharge=g['discharge'],grid=total))
 # Full out-of-scope exact check through reverse byte patches; text proof on actual bytes.
 inv=raw
 for a,k,o,n in reversed(edits):
  assert inv.count(n)==1,a
  inv=inv.replace(n,o,1)
 assert inv==before
 for r in R:
  assert plain(H.pm(raw,r['anchor']).group())==r['new'],r['anchor']
 for a in M['missing_models']:
  assert plain(H.pm(raw,a).group())==oldlocks[a]['text'],a
 out=ROOT/'w27-28-v4-native-pilot.docx'
 with zipfile.ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),raw if i.filename=='word/document.xml' else z.read(i.filename))
 with zipfile.ZipFile(out) as w:
  assert all(w.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml')
 report={"format":"anchored_raw_ooxml_reversible_v1","base_sha256":M['base_sha256'],"candidate_sha256":sha(out.read_bytes()),"base_xml_sha256":sha(before),"candidate_xml_sha256":sha(raw),"part":"word/document.xml","anchors":len(R),"geometry":checks,"inverse_exact":True,"all_other_parts_exact":True,"edits":[dict(anchor=a,kind=k,old=o.decode(),new=n.decode(),old_sha256=sha(o),new_sha256=sha(n)) for a,k,o,n in edits]}
 (ROOT/'native-v4-reversible.json').write_text(json.dumps(report,ensure_ascii=False,separators=(',',':')))
 (ROOT/'native-v4-manifest.json').write_text(json.dumps({**M,"source_locks":oldlocks,"rows":R},ensure_ascii=False,separators=(',',':')))
 def mini(name,rows):
  root=E.Element(W+'document');body=E.SubElement(root,W+'body')
  for a,t in rows:
   p=E.SubElement(body,W+'p',{W14+'paraId':a});E.SubElement(E.SubElement(p,W+'r'),W+'t').text=t
  with zipfile.ZipFile(ROOT/name,'w',zipfile.ZIP_DEFLATED) as z:z.writestr('word/document.xml',E.tostring(root))
 # Existing revisions all scored separately before; only exact 44 selected + alternate formulations + 12 missing.
 mini('new-selected.docx',[(r['anchor'],r['new']) for r in R]+[(a,oldlocks[a]['text']) for a in M['missing_models']])
 mini('alternate.docx',[(r['anchor'],r['first'] if r['new']==r['second'] else r['second']) for r in R])
 print(json.dumps({k:v for k,v in report.items() if k not in ('edits','geometry')},ensure_ascii=False),len(checks),len(edits),flush=True)