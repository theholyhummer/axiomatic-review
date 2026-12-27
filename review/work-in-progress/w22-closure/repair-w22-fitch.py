from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as C
import hashlib,json,copy,re
D=Path(__file__).parent;src=D/'w22-native-existing-pilot.docx';out=D/'w22-native-fitch-candidate.docx';W,P=C.W,C.P;DOC='word/document.xml';sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda n:E.tostring(n,method='c14n',exclusive=True)
# Inclusive live assumptions; discharge/conditional results return to containing scope. The two universal claims at 134 and 371 are NOT deemed discharged: those rows remain scientifically held.
# Explicit subject-test or branch introduced inside a wider hypothesis receives its own rail.
intervals=[(1,72,'صفة مقومة مغايرة؛ خلف ٧٢'),(16,25,'مادة المحمول'),(27,38,'مادة الدعوى'),(40,45,'عين التوقف لا مجرد المعية'),(47,54,'شرط القوام'),(56,63,'رفض التلازم الخالي من القوام'),(74,81,'فرض اتحاد الحامل مع كثرة جهات الأخذ'),(87,133,'المطلوب الكلي غير مغلق؛ فحص الفرض'),(91,95,'شق المغاير المقوم'),(100,108,'شق كفاية ثبوت في مورد واحد'),(113,117,'شق التوقف على المغاير'),(125,127,'تقويم حفظ المطابق وسلب التصديق'),(129,130,'فرض التوقف المتقابل'),(135,148,'فحص فرض البساطة'),(150,155,'رد كفاية التحليل'),(182,197,'فحص فرض صرف الوجود'),(203,246,'فحص الوجوب المحمول؛ لا دعوى نفي المصداق'),(210,217,'شق السلب'),(218,246,'شق الثبوت'),(221,230,'شق زيادة جهة المحمول'),(232,246,'شق انتفاء المغايرة'),(247,256,'فرض اختلاف جهات الصفات'),(258,281,'فرض أصالة الوجود'),(271,280,'فرض الاستدلال بالشدة'),(282,286,'فرض كفاية الحمل الأولي'),(292,315,'فرض استخراج المصداق من مجرد الذهن'),(322,326,'فرض توقف النفي على مصداق عدم محض'),(334,370,'فحص الدعوى على معنون مفروض؛ ٣٧١ غير مغلق'),(362,364,'فرض كفاية مجرد تصور الأثر'),(372,382,'فرض حمل الوجوب على بنية نفس الأمر')]
with ZipFile(src) as z:
 root=E.fromstring(z.read(DOC));body=root.find(W+'body');original=list(body);old_canon=[sha(canon(x)) for x in original];old_all=[(p.get(P),C.txt(p)) for p in root.iter(W+'p') if p.get(P)];assert len({k for k,t in old_all})==len(old_all);by={p.get(P):p for p in root.iter(W+'p') if p.get(P)};sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
 def top(p):
  while p.getparent() is not body:p=p.getparent()
  return p
 a,b=top(by['2449A5F2']),top(by['333DAABD']);at=body.index(a);end=body.index(b)+1;selected=list(body)[at:end];oldblocks=[copy.deepcopy(n) for n in selected];oldhash=[sha(canon(n)) for n in oldblocks];
 ps=[]
 for n in selected:
  assert n.tag in (W+'p',W+'tbl')
  for p in n.iter(W+'p'):
   if p.get(P):ps.append(p)
   else:assert not C.txt(p).strip() and not list(p.iter(W+'drawing')) and not list(p.iter(W+'footnoteReference'))
 assert ps[0] is by['2449A5F2'] and ps[-1] is by['333DAABD']
 numbers={int(m[1]):p for p in ps if (m:=re.match(r'^\s*(\d+)',C.txt(p)))};assert set(numbers)==set(range(1,388)),sorted(set(range(1,388))-set(numbers));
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
  t=C.make_grid(body,g,depth,starts,width);C.prop(t.find(W+'tblPr'),'tblCaption',val='W22_FitchRepair_'+g[0].get(P));tables.append(t)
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
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'intervals':intervals,'scope_groups':len(groups),'scope_rows':len(depth),'openings':len(starts),'max_depth':max(depth.values()),'geometry_by_pid':depth,'opening_anchors':sorted(starts),'proof_paragraphs_preserved':len(numbers),'old_canonical_nodes':oldhash,'all_paragraph_ids_and_text_exact':True,'outside_nodes_canonical_exact':True,'reverse_body_canonical_exact':True,'other_zip_parts_byte_exact':True,'status':'W22 geometry candidate only; universal theorem remains held and no publication'};(D/'native-fitch-repair-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print({k:v for k,v in report.items() if not isinstance(v,(list,dict))})
