from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as C
import hashlib,json,copy,re
D=Path(__file__).parent;src=D/'w25-native-existing-pilot.docx';out=D/'w25-native-fitch-candidate.docx';W,P=C.W,C.P;DOC='word/document.xml';sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda n:E.tostring(n,method='c14n',exclusive=True)
# Inclusive live assumptions; discharge/conditional results return to containing scope. The two universal claims at 134 and 371 are NOT deemed discharged: those rows remain scientifically held.
# Explicit subject-test or branch introduced inside a wider hypothesis receives its own rail.
intervals=[(1,145,'فرض الوصل المشروط'),(6,7,'رد انتفاء المحمول'),(8,9,'رد انتفاء الشرط'),(10,11,'رد انتفاء الموجودات'),(20,25,'رد سلب التمييز'),(27,32,'اختبار دعوى التشكيك'),(34,39,'رد الهوية من جهة الصدق'),(41,48,'رد التمايز العرضي المحض'),(50,56,'اختبار وصف الجريان (النتيجة محجوزة)'),(61,68,'رد سلب التجدد'),(70,73,'فرض الاسم فقط (النتيجة محجوزة)'),(77,85,'رد وحدة الحركة العينية'),(87,96,'رد العرض المحض'),(98,104,'رد اتحاد الحقيقة من جهة الفعلية'),(107,113,'رد لزوم الآنات المفصولة'),(115,121,'رد سلب طرفية النسبة'),(123,128,'رد وحدة العين لعموم الحكم'),(130,135,'رد اتحاد العين من وحدة المفهوم')]
with ZipFile(src) as z:
 root=E.fromstring(z.read(DOC));body=root.find(W+'body');original=list(body);old_canon=[sha(canon(x)) for x in original];old_all=[(p.get(P),C.txt(p)) for p in root.iter(W+'p') if p.get(P)];assert len({k for k,t in old_all})==len(old_all);by={p.get(P):p for p in root.iter(W+'p') if p.get(P)};sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
 def top(p):
  while p.getparent() is not body:p=p.getparent()
  return p
 a,b=top(by['5EB115AE']),top(by['0F690C14']);at=body.index(a);end=body.index(b)+1;selected=list(body)[at:end];oldblocks=[copy.deepcopy(n) for n in selected];oldhash=[sha(canon(n)) for n in oldblocks];
 ps=[]
 for n in selected:
  assert n.tag in (W+'p',W+'tbl')
  for p in n.iter(W+'p'):
   if p.get(P):ps.append(p)
   else:assert not C.txt(p).strip() and not list(p.iter(W+'drawing')) and not list(p.iter(W+'footnoteReference'))
 assert ps[0] is by['5EB115AE'] and ps[-1] is by['0F690C14']
 numbers={int(m[1]):p for p in ps if (m:=re.match(r'^\s*(\d+)',C.txt(p)))};assert set(numbers)==set(range(1,147)),sorted(set(range(1,147))-set(numbers));
 for n in selected:body.remove(n)
 for i,p in enumerate(ps):body.insert(at+i,p)
 depth={};starts=set();records=[]
 for number,p in numbers.items():
  k=p.get(P);active=[v for v in intervals if v[0]<=number<=v[1]]
  if active:depth[k]=len(active)
  if any(v[0]==number for v in active):starts.add(k)
 groups=[];g=[]
 for p in ps:
  if p.get(P) in depth:g.append(p)
  elif g:groups.append(g);g=[]
 if g:groups.append(g)
 tables=[]
 for g in groups:
  t=C.make_grid(body,g,depth,starts,width);C.prop(t.find(W+'tblPr'),'tblCaption',val='W25_FitchRepair_'+g[0].get(P));tables.append(t)
  for tr in t.findall(W+'tr'):
   cs=tr.findall(W+'tc');p=next(p for p in cs[-1].iter(W+'p') if p.get(P));k=p.get(P);assert len(cs)==depth[k]+1
   got=[[E.QName(x).localname for x in c.find(W+'tcPr/'+W+'tcBorders') if x.get(W+'val')=='single'] for c in cs];assert got==[['right']]*depth[k]+[['bottom'] if k in starts else []]
 # Original non-table numeric rows retain formatting unless they had an obsolete scope border. Headings always retain their original paragraphs and styles.
 for n,p in numbers.items():
  if p.get(P) not in depth:C.text_format(p)
 newtops=[]
 for p in ps:
  n=top(p)
  if n not in newtops:newtops.append(n)
 assert set(newtops)==set(tables)|{p for p in ps if p.get(P) not in depth};assert list(body)[at:at+len(newtops)]==newtops
 assert [(p.get(P),C.txt(p)) for p in root.iter(W+'p') if p.get(P)]==old_all
 assert [sha(canon(n)) for n in body if n not in newtops]==[h for n,h in zip(original,old_canon) if n not in selected]
 y=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
 for n in newtops:body.remove(n)
 for i,n in enumerate(oldblocks):body.insert(at+i,n)
 assert [sha(canon(n)) for n in body]==old_canon
 with ZipFile(out,'w') as o:
  o.comment=z.comment
  for info in z.infolist():o.writestr(copy.copy(info),y if info.filename==DOC else z.read(info.filename))
 with ZipFile(out) as o:assert o.testzip() is None and all(z.read(n)==o.read(n) for n in z.namelist() if n!=DOC)
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'intervals':intervals,'scope_groups':len(groups),'scope_rows':len(depth),'openings':len(starts),'max_depth':max(depth.values()),'geometry_by_pid':depth,'opening_anchors':sorted(starts),'proof_paragraphs_preserved':len(numbers),'old_canonical_nodes':oldhash,'all_paragraph_ids_and_text_exact':True,'outside_nodes_canonical_exact':True,'reverse_body_canonical_exact':True,'other_zip_parts_byte_exact':True,'status':'W25 native geometry; outer conditional, 52/57/74/140 scientific holds not validated; no W20 global bridge or publication'};(D/'w25-native-fitch-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print({k:v for k,v in report.items() if not isinstance(v,(list,dict))})
