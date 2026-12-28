#!/usr/bin/env python3
"""Scoped reversible author-branch restoration candidate. No main writes."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import argparse, hashlib, copy, json, difflib
p=argparse.ArgumentParser()
p.add_argument("--base",required=True);p.add_argument("--ledger",required=True);p.add_argument("--output",required=True)
a=p.parse_args()
h=lambda b:hashlib.sha256(b).hexdigest()
sha=lambda s:h(s.encode())
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
S='{http://www.w3.org/XML/1998/namespace}space'
doc='word/document.xml'
c14n=lambda q:E.tostring(q,method='c14n',exclusive=True)
vis=lambda q:''.join(n.text or '' for n in q.iter(W+'t'))
j=json.load(open(a.ledger)); rows=j['rows']; target={r['anchor'] for r in rows}
assert len(rows)==len(target)==74
assert h(Path(a.base).read_bytes())==j['base_sha256']
assert not Path(a.output).exists() and Path(a.output).resolve()!=Path(a.base).resolve()
with ZipFile(a.base) as z:
 root=E.fromstring(z.read(doc),parser=E.XMLParser(huge_tree=True))
 ps=list(root.iter(W+'p')); by={x.get(A):x for x in ps if x.get(A)}
 assert len(by)==sum(1 for x in ps if x.get(A))
 before=h(c14n(root))
 other={k:h(c14n(x)) for k,x in by.items() if k not in target}
 for k,lock in j['source_locks'].items():
  assert vis(by[k])==lock['text'] and sha(vis(by[k]))==lock['sha'],k
 for lock in j['held_unmodified']:
  assert sha(vis(by[lock['anchor']]))==lock['old_sha256'],lock['anchor']
 outrows=[]
 for r in rows:
  q=by[r['anchor']];nodes=list(q.iter(W+'t'))
  assert q.getparent().tag==W+'body'
  assert vis(q)==r['old'] and sha(vis(q))==r['old_sha256']
  assert [n.text or '' for n in nodes]==r['old_slots']
  assert [n.get(S) for n in nodes]==r['old_space']
  assert not any(x.tag.startswith(M) or x.tag in {W+'footnoteReference',W+'endnoteReference',W+'fldChar',W+'instrText',W+'object',W+'drawing',W+'hyperlink',W+'ins',W+'del'} for x in q.iter()),r['anchor']
  # First preserve equal characters in existing text runs, then distribute replacements into adjacent originals.
  pos=[]
  for i,v in enumerate(r['old_slots']):pos += [i]*len(v)
  assert len(pos)==len(r['old']) and pos
  buckets=[[] for _ in nodes]
  for op,b,c,d,e in difflib.SequenceMatcher(None,r['old'],r['new'],autojunk=False).get_opcodes():
   if op=='equal':
    for k,ch in zip(pos[b:c],r['new'][d:e]):buckets[k].append(ch)
   elif op in {'insert','replace'}:
    k=pos[b] if b<len(pos) else pos[-1]
    buckets[k].append(r['new'][d:e])
  newslots=[''.join(x) for x in buckets]
  assert ''.join(newslots)==r['new']
  for x,t in zip(nodes,newslots):
   x.text=t
   if t!=t.strip():x.set(S,'preserve')
  assert vis(q)==r['new']
  outrows.append({'anchor':r['anchor'],'old':r['old'],'new':r['new'],'old_sha256':r['old_sha256'],'new_sha256':sha(r['new']),'old_slots':r['old_slots'],'new_slots':newslots,'old_space':r['old_space'],'source_scope':r['source_scope']})
 assert all(h(c14n(by[k]))==v for k,v in other.items())
 raw=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
 for r in outrows:
  for x,t,space in zip(by[r['anchor']].iter(W+'t'),r['old_slots'],r['old_space']):
   x.text=t
   if space is None:x.attrib.pop(S,None)
   else:x.set(S,space)
 assert h(c14n(root))==before
 with ZipFile(a.output,'w') as o:
  o.comment=z.comment
  for info in z.infolist():o.writestr(copy.copy(info),raw if info.filename==doc else z.read(info.filename))
 with ZipFile(a.output) as o:
  assert o.testzip() is None
  assert all(z.read(k)==o.read(k) for k in z.namelist() if k!=doc)
 report={'base_sha256':j['base_sha256'],'output_sha256':h(Path(a.output).read_bytes()),'outside_paragraphs_exact':True,'inverse_document_c14n_exact':True,'other_zip_entries_exact':True,'records':outrows,'material_unresolved':True,'models_pending':True}
 Path(a.output+'.report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
 Path(a.output+'.model-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':'restored','text':r['new']} for r in outrows],ensure_ascii=False,indent=2))
 print(json.dumps({k:v for k,v in report.items() if k!='records'}))
