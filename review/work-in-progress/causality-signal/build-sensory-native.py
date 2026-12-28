#!/usr/bin/env python3
"""Exact anchored sensory-causality ordinary signal, isolated native candidate."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import hashlib,json,copy,sys,re,argparse
p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--base-sha',required=True);p.add_argument('--output',required=True);p.add_argument('--fitch-dir',required=True);p.add_argument('--version',choices=['first','second'],default='second')
a=p.parse_args();sys.path.insert(0,a.fitch_dir);import continuous_fitch as C
W,A,M=C.W,C.P,C.M;S='{http://www.w3.org/XML/1998/namespace}space'
D=Path(__file__).parent;L=json.load(open(D/'sensory-source-locks.json'));V=json.load(open(D/'sensory-causality-two-versions.json'));v=1 if a.version=='first' else 2
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(Path(a.base).read_bytes())==a.base_sha
assert Path(a.base).resolve()!=Path(a.output).resolve() and not Path(a.output).exists()
DOC='word/document.xml'
def txt(n):return ''.join(t.text or '' for t in n.iter(W+'t'))
def canon(n):return E.tostring(n,method='c14n',exclusive=True)
def ids(n):return [q.get(A) for q in n.iter(W+'p') if q.get(A)]
with ZipFile(a.base) as z:
 r=E.fromstring(z.read(DOC),parser=E.XMLParser(huge_tree=True));body=r.find(W+'body');by={q.get(A):q for q in r.iter(W+'p') if q.get(A)}
 assert len(by)==len(ids(r))
 for k,entry in L['locks'].items():assert k in by and sha(txt(by[k]).encode())==entry['sha'],('source changed; reverify',k)
 left=by[L['placement']['after']];right=by[L['placement']['before']]
 assert left.getparent() is body and right.getparent() is body
 at=body.index(left)+1;assert all(not txt(n).strip() for n in list(body)[at:body.index(right)])
 original=[sha(canon(n)) for n in body]
 T={'heading':'7D495000','preamble':'7D495001','proof':'6E3E7C2F','objection':'7D495006'}
 used=set(ids(r));newids=set();records=[];proof={};models=[];q=0
 def fresh():
  global q
  q+=1;k=f'7ACD{q:04X}';assert k not in used
  used.add(k);newids.add(k);return k
 def para(tid,k,content):
  old=by[tid];pp=copy.deepcopy(old);pp.set(A,k)
  for key in list(pp.attrib):
   if key.endswith('textId'):pp.attrib.pop(key)
  for child in list(pp):
   if child.tag!=W+'pPr':pp.remove(child)
  prop=pp.find(W+'pPr');assert prop is not None
  for key in ['sectPr','framePr','pBdr','numPr']:
   for child in prop.findall(W+key):prop.remove(child)
  src=next(n for n in old.findall(W+'r') if n.find(W+'t') is not None and re.search('[\u0600-\u06ff]',n.find(W+'t').text or ''))
  run=E.SubElement(pp,W+'r');rp=src.find(W+'rPr')
  if rp is not None:run.append(copy.deepcopy(rp))
  t=E.SubElement(run,W+'t');t.text=content
  if content!=content.strip():t.set(S,'preserve')
  assert txt(pp)==content
  return pp
 for row in V:
  k=fresh();kind=row[0];text=row[v]
  pp=para(T[kind],k,text);body.insert(at,pp);at+=1
  record={'anchor':k,'text':text,'type':kind,'sha256':sha(text.encode())};records.append(record)
  for i,x in enumerate(['first','second'],1):models.append({'anchor':k,'version':x,'text':row[i]})
  if kind=='proof':
   m=re.match(r'([٠-٩]+) ',text);assert m
   step=int(m.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')));assert step not in proof;proof[step]=pp
 assert sorted(proof)==list(range(1,8))
 sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
 scope=[3,4];g=[proof[n] for n in scope]
 tab=C.make_grid(body,g,{q.get(A):1 for q in g},{g[0].get(A)},width);C.prop(tab.find(W+'tblPr'),'tblCaption',val='SensoryCausalModel')
 # Split local hypothesis 5 at first post-assumption sentence; exact existing text.
 pp=proof[5];full=txt(pp);cut=full.find('(فرض الخلف).')
 assert cut>=0
 cut+=len('(فرض الخلف).')
 first,second=full[:cut],full[cut:]
 node=next(pp.iter(W+'t'));node.text=first
 k=fresh();secondp=para(T['proof'],k,second);body.insert(body.index(pp)+1,secondp)
 assert txt(pp)+txt(secondp)==full
 C.make_grid(body,[pp,secondp],{pp.get(A):1,k:1},{pp.get(A)},width)
 records.append({'anchor':k,'type':'proof5-continuation','text':second,'sha256':sha(second.encode())})
 # The two formulations of step 5 both independently split after the same explicit label.
 for row in V:
  if row[0]=='proof' and row[1].startswith('٥ '):
   for i,label in enumerate(['first','second'],1):
    s=row[i];cut=s.index('(فرض الخلف).')+len('(فرض الخلف).')
    for x in models:
     if x['anchor']==pp.get(A) and x['version']==label:x['text']=s[:cut]
    models.append({'anchor':k,'version':label,'text':s[cut:]})
 for rec in records:
  if rec['anchor']==pp.get(A):rec['text']=first;rec['sha256']=sha(first.encode())
 assert [sha(canon(n)) for n in body if not set(ids(n))&newids]==original
 assert len(ids(r))==len(set(ids(r)))
 raw=E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
 with ZipFile(a.output,'w') as out:
  out.comment=z.comment
  for inf in z.infolist():out.writestr(copy.copy(inf),raw if inf.filename==DOC else z.read(inf.filename))
 with ZipFile(a.output) as out:
  assert out.testzip() is None and all(out.read(n)==z.read(n) for n in z.namelist() if n!=DOC)
 report={'status':'isolated text/native scope; final visual, source and models pending','base_sha256':a.base_sha,'output_sha256':sha(Path(a.output).read_bytes()),'source_locks_verified':len(L['locks']),'outside_c14n_and_other_zip_parts_preserved':True,'records':records,'fitch_scopes':[[3,4],[5,5]],'ids':sorted(newids)}
 Path(a.output+'.report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
 Path(a.output+'.model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2))
 print(json.dumps({k:v for k,v in report.items() if k not in ['records','ids']},ensure_ascii=False))
