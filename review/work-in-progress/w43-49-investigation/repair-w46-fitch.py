from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as C
import copy,hashlib,json,re
D=Path(__file__).parent;src=D/'w46-native-existing-candidate.docx';out=D/'w46-native-fitch-candidate.docx';W,P=C.W,C.P;DOC='word/document.xml';sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda n:E.tostring(n,method='c14n',exclusive=True)
scopes=[('main','527EBEEE','3513AA5B',47,[(4,39),(6,11),(13,19),(21,31),(33,38),(41,41),(43,43),(45,45)]),('marx_internal','7A4C001A','7A4C004F',52,[(3,12),(8,9),(10,11),(15,16),(18,19),(24,27),(29,30),(32,33),(38,39),(45,47),(49,50)]),('marx_external','7A4C0074','7A4C00BC',70,[(3,13),(7,8),(9,11),(12,13),(15,16),(18,19),(24,27),(29,30),(32,33),(38,39),(40,41),(43,44),(46,47),(53,54),(56,59),(57,58),(64,67),(65,66)])]
with ZipFile(src)as z:
 root=E.fromstring(z.read(DOC));body=root.find(W+'body');before=[sha(canon(n))for n in body];orig_sig=C.signature(root);by={p.get(P):p for p in root.iter(W+'p')if p.get(P)};sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'));undo=[];report=[]
 def top(p):
  while p.getparent()is not body:p=p.getparent()
  return p
 for label,start,end,nmax,intervals in scopes:
  first,last=top(by[start]),top(by[end]);at=body.index(first);stop=body.index(last)+1;selected=list(body)[at:stop];oldblocks=[copy.deepcopy(n)for n in selected];ps=[]
  for n in selected:
   assert n.tag in (W+'p',W+'tbl')
   for p in n.iter(W+'p'):
    if p.get(P):ps.append(p)
    else:assert not C.txt(p).strip()and not list(p.iter(W+'drawing'))and not list(p.iter(W+'footnoteReference'))
  assert ps[0] is by[start]and ps[-1]is by[end]
  numbers={int(m[1]):p for p in ps if (m:=re.match(r'^\s*(\d+)',C.txt(p)))};assert set(numbers)==set(range(1,nmax+1)),(label,sorted(set(range(1,nmax+1))-set(numbers)))
  for n in selected:body.remove(n)
  for i,p in enumerate(ps):body.insert(at+i,p)
  depth={};openings=set()
  for num,p in numbers.items():
   active=[v for v in intervals if v[0]<=num<=v[1]];k=p.get(P)
   if active:depth[k]=len(active)
   if any(v[0]==num for v in active):openings.add(k)
  groups=[];g=[]
  for p in ps:
   if p.get(P)in depth:g.append(p)
   elif g:groups.append(g);g=[]
  if g:groups.append(g)
  tables=[]
  for g in groups:
   t=C.make_grid(body,g,depth,openings,width);C.prop(t.find(W+'tblPr'),'tblCaption',val='W46_'+label+'_'+g[0].get(P));tables.append(t)
   for tr in t.findall(W+'tr'):
    cs=tr.findall(W+'tc');p=next(p for p in cs[-1].iter(W+'p')if p.get(P));k=p.get(P);assert len(cs)==depth[k]+1
    got=[[E.QName(x).localname for x in c.find(W+'tcPr/'+W+'tcBorders')if x.get(W+'val')=='single']for c in cs];assert got==[['right']]*depth[k]+[['bottom']if k in openings else []]
  for n,p in numbers.items():
   if p.get(P)not in depth:C.text_format(p)
  new=[]
  for p in ps:
   node=top(p)
   if node not in new:new.append(node)
  assert set(new)==set(tables)|{p for p in ps if p.get(P)not in depth};assert list(body)[at:at+len(new)]==new
  undo.append((at,new,oldblocks));report.append({'scope':label,'steps':len(numbers),'tables':len(groups),'rails_rows':len(depth),'openings':sorted(openings),'max_depth':max(depth.values()),'intervals':intervals,'old_canonical_nodes':[sha(canon(n))for n in oldblocks]})
 assert C.signature(root)==orig_sig
 y=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
 for at,new,old in reversed(undo):
  for n in new:body.remove(n)
  for i,n in enumerate(old):body.insert(at+i,n)
 assert [sha(canon(n))for n in body]==before
 with ZipFile(out,'w')as o:
  o.comment=z.comment
  for n in z.infolist():o.writestr(copy.copy(n),y if n.filename==DOC else z.read(n.filename))
 with ZipFile(out)as o:assert o.testzip()is None and all(z.read(n)==o.read(n)for n in z.namelist()if n!=DOC)
 q={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'scopes':report,'all_ids_and_text_exact':True,'canonical_body_inverse_exact':True,'other_zip_parts_exact':True};(D/'w46-native-fitch-report.json').write_text(json.dumps(q,ensure_ascii=False,indent=1));print(q['candidate_sha256'],[(r['scope'],r['steps'],r['tables'],r['rails_rows'],len(r['openings']),r['max_depth'])for r in report])
