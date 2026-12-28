#!/usr/bin/env python3
"""Insert isolated causality ordinary signal and native source table. The tree
geometry itself is a reserved paragraph for the root's Word-native diagram builder.
Never overwrite the source. Source mismatches require manual re-verification.
"""
import argparse,json,sys,copy,hashlib,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
p=argparse.ArgumentParser()
p.add_argument('--base',required=True);p.add_argument('--base-sha',required=True)
p.add_argument('--output',required=True);p.add_argument('--fitch-dir',required=True)
p.add_argument('--version',choices=['first','second'],default='second')
a=p.parse_args()
sys.path.insert(0,a.fitch_dir);import continuous_fitch as C
W,A,M=C.W,C.P,C.M
I=W+'id';S='{http://www.w3.org/XML/1998/namespace}space';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';REL='{http://schemas.openxmlformats.org/package/2006/relationships}'
D=Path(__file__).parent
V=json.load(open(D/'causality-two-versions.json'))
L=json.load(open(D/'causality-source-locks-and-tree.json'))
ver=1 if a.version=='first' else 2
sha=lambda x:hashlib.sha256(x).hexdigest()
def txt(n):return ''.join(t.text or '' for t in n.iter(W+'t'))
def canon(n):return E.tostring(n,method='c14n',exclusive=True)
def ids(n):return [x.get(A) for x in n.iter(W+'p') if x.get(A)]
def parse(b):return E.fromstring(b,parser=E.XMLParser(huge_tree=True))
assert sha(Path(a.base).read_bytes())==a.base_sha
assert Path(a.base).resolve()!=Path(a.output).resolve() and not Path(a.output).exists()
DOC='word/document.xml';FN='word/footnotes.xml';RELS='word/_rels/footnotes.xml.rels'
with ZipFile(a.base) as z:
 root=parse(z.read(DOC));fn=parse(z.read(FN))
 rels=parse(z.read(RELS)) if RELS in z.namelist() else E.Element(REL+'Relationships',nsmap={None:REL[1:-1]})
 body=root.find(W+'body');by={q.get(A):q for q in root.iter(W+'p') if q.get(A)}
 assert len(by)==len(ids(root))
 locks=L['locks']['broad-recovery/broad-7a283dd2.docx']
 for k,v in locks.items():assert k in by and sha(txt(by[k]).encode())==v['sha'],('source changed, verify explicitly',k)
 left=by[L['placement']['after']];right=by[L['placement']['before']]
 assert left.getparent() is body and right.getparent() is body
 at=body.index(left)+1
 assert all(not txt(n).strip() for n in list(body)[at:body.index(right)]), 'blocked insert; inspect intervening content'
 oldbody=[sha(canon(n)) for n in body];oldnotes=[sha(canon(n)) for n in fn];oldrels=[sha(canon(n)) for n in rels]
 oldrefs=[n.get(I) for n in root.iter(W+'footnoteReference')]
 used=set(ids(root))|set(ids(fn));new_ids=set();new_notes=set();new_rels=set()
 noteid=max(int(n.get(I)) for n in fn)
 nrtemplate=next(x for x in root.iter(W+'r') if x.find(W+'footnoteReference') is not None)
 ftemplate=next(n for n in reversed(list(fn)) if n.get(I) not in ('-1','0') and len(n.findall(W+'p'))==1 and len(list(n.iter(W+'footnoteRef')))==1)
 # actual native templates; use local original ordinary signal styles.
 templates={'heading':'19A4B302','preamble':'08F77590','definition':'2FE56671','proof':'2FE56671','objection':'0AF0FC34','diagram':'19A4B302'}
 for k in templates.values():assert k in by
 records=[];notes=[];tree_rows=[];proof={};model=[]
 qid=0
 def fresh():
  global qid
  qid+=1;k=f'7ACB{qid:04X}';assert k not in used,('anchor collision',k)
  used.add(k);new_ids.add(k);return k
 def copy_p(tid,k):
  tpl=by[tid];q=copy.deepcopy(tpl);q.set(A,k)
  for key in list(q.attrib):
   if key.endswith('textId'):q.attrib.pop(key)
  for ch in list(q):
   if ch.tag!=W+'pPr':q.remove(ch)
  pp=q.find(W+'pPr');assert pp is not None
  for prop in ['sectPr','framePr','pBdr','numPr']:
   for ch in pp.findall(W+prop):pp.remove(ch)
  return q,tpl
 def run(tpl,s):
  old=next(n for n in tpl.findall(W+'r') if n.find(W+'t') is not None and re.search('[\u0600-\u06ff]',n.find(W+'t').text or ''))
  r=E.Element(W+'r');p=old.find(W+'rPr')
  if p is not None:r.append(copy.deepcopy(p))
  nn=E.SubElement(r,W+'t');nn.text=s
  if s!=s.strip():nn.set(S,'preserve')
  return r
 def note(q,key):
  global noteid
  noteid+=1;ni=str(noteid);new_notes.add(ni)
  r=copy.deepcopy(nrtemplate)
  for ch in list(r):
   if ch.tag not in [W+'rPr',W+'footnoteReference']:r.remove(ch)
  r.find(W+'footnoteReference').set(I,ni);q.append(r)
  n=copy.deepcopy(ftemplate);n.set(I,ni);pn=n.find(W+'p')
  a=fresh();pn.set(A,a)
  for key2 in list(pn.attrib):
   if key2.endswith('textId'):pn.attrib.pop(key2)
  for ch in list(pn):
   if ch.tag!=W+'pPr' and not list(ch.iter(W+'footnoteRef')):pn.remove(ch)
  s=L['primary'][key];rid='rIdCauseSignal'+ni
  assert not any(x.get('Id')==rid for x in rels)
  E.SubElement(rels,REL+'Relationship',Id=rid,Type=R[1:-1]+'/hyperlink',Target=s['url'],TargetMode='External')
  new_rels.add(rid);hy=E.SubElement(pn,W+'hyperlink',{R+'id':rid})
  rr=E.SubElement(hy,W+'r');tt=E.SubElement(rr,W+'t');tt.set(S,'preserve');tt.text=' '+s[a_version]
  fn.append(n);assert txt(pn).strip()==s[a_version]
  notes.append({'anchor':q.get(A),'id':ni,'note_anchor':a,'text':s[a_version],'url':s['url'],'source':key})
  for v in ['first','second']:model.append({'anchor':a,'version':v,'text':s[v]})
 a_version=a.version
 def ins(n):
  global at
  body.insert(at,n);at+=1
 def addrow(kind,versions,srcs=()):
  k=fresh();content=versions[ver];q,t=copy_p(templates[kind],k)
  # historical sources are both attached immediately after their shared source sentence.
  off=len(content)
  if srcs:
   phrase='الفصل الثاني.'
   i=content.find(phrase)
   if i>=0:off=i+len(phrase)
  if off:q.append(run(t,content[:off]))
  for key in srcs:note(q,key)
  if off<len(content):q.append(run(t,content[off:]))
  assert txt(q)==content
  ins(q);records.append({'anchor':k,'type':kind,'text':content,'sha256':sha(content.encode())})
  for i,v in enumerate(['first','second'],1):model.append({'anchor':k,'version':v,'text':versions[i]})
  if kind=='proof':
   m=re.match(r'([٠-٩]+) ',content);assert m
   step=int(m.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')))
   assert step not in proof;proof[step]=q
  return q
 # copy ONLY the nested native Qabli0 reference table, NOT its outer figure container or art.
 oldtab=by['7AF70020'].getprevious()
 ntable=next(t for t in oldtab.iter(W+'tbl') if len(t.findall(W+'tr'))>=2 and txt(t.findall(W+'tr')[0])=='الرمزالمستند')
 sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
 fig_anchor=None
 def reference_table():
  table=copy.deepcopy(ntable);trs=table.findall(W+'tr');header=copy.deepcopy(trs[0]);sample=copy.deepcopy(trs[1])
  for t in trs:table.remove(t)
  leaves=[leaf for branch in L['tree']['branches'] for leaf in branch['leaves']]
  def row(t,values,which):
   rr=copy.deepcopy(t)
   for tc,s in zip(rr.findall(W+'tc'),values):
    pp=tc.find(W+'p')
    ap=fresh();pp.set(A,ap)
    for key in list(pp.attrib):
     if key.endswith('textId'):pp.attrib.pop(key)
    for x in list(pp):
     if x.tag!=W+'pPr':pp.remove(x)
    r=E.SubElement(pp,W+'r');n=E.SubElement(r,W+'t');n.text=s
    tree_rows.append({'anchor':ap,'type':which,'text':s})
    for v in ['first','second']:model.append({'anchor':ap,'version':v,'text':s})
   return rr
  table.append(row(header,L['tree']['tableColumns'],'diagram-header'))
  for leaf in leaves:table.append(row(sample,[leaf['marker'],leaf['source']],'diagram-source'))
  pr=table.find(W+'tblPr');tw=pr.find(W+'tblW')
  if tw is not None:tw.set(W+'w',str(width));tw.set(W+'type','dxa')
  grid=table.find(W+'tblGrid');cols=grid.findall(W+'gridCol')
  assert len(cols)==2
  widths=[1600,width-1600]
  for col,w in zip(cols,widths):col.set(W+'w',str(w))
  for tr in table.findall(W+'tr'):
   for tc,w in zip(tr.findall(W+'tc'),widths):
    cw=tc.find(W+'tcPr/'+W+'tcW')
    if cw is not None:cw.set(W+'w',str(w));cw.set(W+'type','dxa')
  assert len(table.findall(W+'tr'))==len(leaves)+1
  return table
 for row in V:
  k=row[0]
  if k=='diagram':
   addrow('diagram',row)
   fig_anchor=fresh();figure,_=copy_p('08F77590',fig_anchor);ins(figure)
   # Reserved blank anchor receives native tree in root builder; no bitmap and no fake geometry.
   records.append({'anchor':fig_anchor,'type':'native-geometry-pending','text':''})
   ins(reference_table())
   footer=L['tree']['footer'];addrow('preamble',['preamble',footer,footer])
  else:addrow(k,row,row[3] if len(row)>3 else [])
 assert sorted(proof)==list(range(1,10))
 for steps in ([3,4,5],[7,8]):
  g=[proof[n] for n in steps];depth={q.get(A):1 for q in g}
  tab=C.make_grid(body,g,depth,{g[0].get(A)},width)
  C.prop(tab.find(W+'tblPr'),'tblCaption',val='CauseSignal'+str(steps[0]))
 assert [sha(canon(n)) for n in body if not set(ids(n))&new_ids]==oldbody
 assert [sha(canon(n)) for n in fn if n.get(I) not in new_notes]==oldnotes
 assert [sha(canon(n)) for n in rels if n.get('Id') not in new_rels]==oldrels
 refs=[n.get(I) for n in root.iter(W+'footnoteReference')]
 assert [x for x in refs if x not in new_notes]==oldrefs
 assert all(refs.count(x)==1 for x in new_notes)
 assert len(ids(root))==len(set(ids(root)))
 raw=lambda x:E.tostring(x,encoding='UTF-8',xml_declaration=True,standalone=True)
 with ZipFile(a.output,'w') as out:
  out.comment=z.comment
  for inf in z.infolist():out.writestr(copy.copy(inf),{DOC:raw(root),FN:raw(fn),RELS:raw(rels)}.get(inf.filename,z.read(inf.filename)))
  if RELS not in z.namelist():out.writestr(RELS,raw(rels))
 with ZipFile(a.output) as out:
  assert out.testzip() is None
  assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in [DOC,FN,RELS])
 report={'status':'native text/table candidate; TREE GEOMETRY RESERVED, root must draw it and visually verify; not final','base_sha256':a.base_sha,'output_sha256':sha(Path(a.output).read_bytes()),'figure_anchor':fig_anchor,'original_xml_c14n_exact':True,'sources_verified':len(locks),'records':records,'notes':notes,'tree_rows':tree_rows,'fitch_ranges':[[3,5],[7,8]],'inserted_ids':sorted(new_ids),'note_ids':sorted(new_notes),'relationship_ids':sorted(new_rels)}
 Path(a.output+'.report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
 Path(a.output+'.model-input.json').write_text(json.dumps(model,ensure_ascii=False,indent=2))
 print(json.dumps({k:v for k,v in report.items() if k not in ['records','notes','tree_rows','inserted_ids']},ensure_ascii=False))
