#!/usr/bin/env python3
"""Scoped W20 five-row text slot pilot; no main publication.
Exact XML guard, preserve original printed ordinal wherever it already exists,
reject protected fields/OMML/note markers. Only intended w:t nodes changed.
"""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import argparse, json, re, difflib, hashlib, copy
p=argparse.ArgumentParser()
p.add_argument('--base',required=True);p.add_argument('--base-sha',required=True)
p.add_argument('--output',required=True);p.add_argument('--version',choices=['first','second'],default='second')
p.add_argument('--ledger',default=str(Path(__file__).with_name('w20-root-provisional-safe23-rebase.json')))
a=p.parse_args()
sha=lambda x:hashlib.sha256(x).hexdigest()
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
S='{http://www.w3.org/XML/1998/namespace}space'
assert sha(Path(a.base).read_bytes())==a.base_sha
assert Path(a.base).resolve()!=Path(a.output).resolve() and not Path(a.output).exists()
ledger=json.load(open(a.ledger))
doc='word/document.xml'
def canon(x):return E.tostring(x,method='c14n',exclusive=True)
def visible(x):return ''.join(n.text or '' for n in x.iter(W+'t'))
prefix=re.compile(r'^(?:[0-9٠-٩]+[.:]?\s+|ت\s*[0-9٠-٩]+\s*\*?\s*[:：]?\s*)')
with ZipFile(a.base) as z:
 root=E.fromstring(z.read(doc),parser=E.XMLParser(huge_tree=True))
 before={x.get(A):sha(canon(x)) for x in root.iter(W+'p') if x.get(A)}
 by={x.get(A):x for x in root.iter(W+'p') if x.get(A)}
 assert len(before)==len(by)==sum(1 for x in root.iter(W+'p') if x.get(A))
 assert a.base_sha==ledger['base_sha256']
 for sk,lock in ledger['sources'].items():
  assert sk in by and visible(by[sk])==lock['text'] and sha(visible(by[sk]).encode())==lock['sha'],('citation source changed; revalidate',sk)
 changed=[]
 for row in ledger['rows']:
  k=row['anchor'];q=by[k];old=visible(q)
  assert old==row['old']['text'] and sha(old.encode())==row['old']['sha'],('source changed',k)
  assert not any(x.tag.startswith(M) or x.tag in {W+'footnoteReference',W+'endnoteReference',W+'fldChar',W+'instrText',W+'object',W+'drawing',W+'hyperlink',W+'ins',W+'del'} for x in q.iter()),('protected material',k)
  ts=list(q.iter(W+'t'));assert ts
  oldslots=[n.text or '' for n in ts];oldspace=[n.get(S) for n in ts]
  new=row[a.version]
  pm=prefix.match(old);pn=prefix.match(new)
  if pm and pn and row.get('preserve_prefix',True):new=pm.group()+new[pn.end():]
  charslot=[]
  for i,s in enumerate(oldslots):charslot.extend([i]*len(s))
  buckets=[[] for n in ts]
  for kind,x,y,u,v in difflib.SequenceMatcher(None,old,new,autojunk=False).get_opcodes():
   if kind=='equal':
    for off,ch in enumerate(new[u:v]):buckets[charslot[x+off]].append(ch)
   elif kind in ['insert','replace']:
    slot=charslot[x] if x<len(charslot) else (charslot[-1] if charslot else 0)
    buckets[slot].append(new[u:v])
  newslots=[''.join(v) for v in buckets];assert ''.join(newslots)==new
  for node,s in zip(ts,newslots):
   node.text=s
   if s!=s.strip():node.set(S,'preserve')
  assert visible(q)==new
  changed.append({'anchor':k,'old':old,'new':new,'old_sha256':sha(old.encode()),'new_sha256':sha(new.encode()),'old_slots':oldslots,'new_slots':newslots,'old_space':oldspace})
 assert all(sha(canon(q))==before[k] for k,q in by.items() if k not in {c['anchor'] for c in changed})
 raw=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
 # Reversible text slots; prove element-level XML inverse for all paragraphs.
 for c in changed:
  q=by[c['anchor']]
  for n,s,space in zip(q.iter(W+'t'),c['old_slots'],c['old_space']):
   n.text=s
   if space is None:n.attrib.pop(S,None)
   else:n.set(S,space)
 assert all(sha(canon(q))==before[k] for k,q in by.items()),'inverse canonical mismatch'
 with ZipFile(a.output,'w') as out:
  out.comment=z.comment
  for inf in z.infolist():out.writestr(copy.copy(inf),raw if inf.filename==doc else z.read(inf.filename))
 with ZipFile(a.output) as out:
  assert out.testzip() is None
  assert all(z.read(k)==out.read(k) for k in z.namelist() if k!=doc)
 print(json.dumps({'status':'pilot only; visual and semantic checks pending','base_sha256':a.base_sha,'output_sha256':sha(Path(a.output).read_bytes()),'outside_xml_exact_c14n':True,'inverse_exact_c14n':True,'records':changed},ensure_ascii=False))
 Path(a.output+'.report.json').write_text(json.dumps({'records':changed},ensure_ascii=False,indent=2))
 models=[]
 for row,c in zip(ledger['rows'],changed):
  for key in (['first','second'] if row['first']!=row['second'] else ['old','new']):
   t=(c['old'] if key=='old' else c['new'] if key=='new' else row[key]);pm=prefix.match(c['old']);pn=prefix.match(t)
   if pm and pn and row.get('preserve_prefix',True):t=pm.group()+t[pn.end():]
   models.append({'anchor':row['anchor'],'version':key,'text':t})
 Path(a.output+'.model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2))
