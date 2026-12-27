from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as C
import hashlib,json,copy,re
D=Path(__file__).parent;src=D/'w21-native-existing-pilot.docx';out=D/'w21-native-fitch-candidate.docx';W,P=C.W,C.P;DOC='word/document.xml';sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda n:E.tostring(n,method='c14n',exclusive=True)
# Each block uses exact original anchor; inclusive intervals contain live assumptions, excluding discharge rows.
plans=[
 {'name':'رد خارج القسمة','first':'3E9288A4','last':'0308AAF3','numbers':(9,17),'scopes':[(9,16)],'why':'١٧ نتيجة عامة عن الأدوار بعد رد خارج الحصر في ١٦'},
 {'name':'انقلاب العرضي','first':'4C559A05','last':'00B66A1C','numbers':(44,50),'scopes':[(44,49)],'why':'رد الفرض في ٤٩ والنتيجة ٥٠ خارج السكة'},
 {'name':'استخراج الترجيح الوجودي','first':'1D633060','last':'41B134C6','numbers':(51,70),'scopes':[(51,69)],'why':'السكة الأصلية انقطعت بعد ٥٨، والخلف في ٦٩، ثم ٧٠ النتيجة'},
 {'name':'رد المصادرة ثم كفاية الظهور للزوم','first':'1569DF38','last':'631CB7EB','numbers':(79,90),'scopes':[(79,84),(86,89)],'why':'٨٥ نتيجة إبطال فرض ٧٩، ثم ٨٦ فرض مستقل لا تابع له و٩٠ نتيجة خارج السكة'},
]
with ZipFile(src) as z:
 root=E.fromstring(z.read(DOC));body=root.find(W+'body');orig_nodes=list(body);orig_canon=[sha(canon(x)) for x in orig_nodes];old_all=[(p.get(P),C.txt(p)) for p in root.iter(W+'p') if p.get(P)];assert len({k for k,t in old_all})==len(old_all);old_by={p.get(P):p for p in root.iter(W+'p') if p.get(P)};sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
 records=[];removed=set();introduced=set();inverse=[]
 for plan in plans:
  a,b=old_by[plan['first']],old_by[plan['last']]
  def top(p):
   while p.getparent() is not body:p=p.getparent()
   return p
  left,right=top(a),top(b);at=body.index(left);end=body.index(right)+1;selected=list(body)[at:end];assert selected and not removed.intersection(selected)
  ps=[]
  for n in selected:
   assert n.tag in (W+'p',W+'tbl')
   for p in n.iter(W+'p'):
    if p.get(P):ps.append(p)
    else:assert not C.txt(p).strip() and not list(p.iter(W+'drawing')) and not list(p.iter(W+'footnoteReference'))
  numbers=[int(re.match(r'^\s*(\d+)',C.txt(p))[1]) for p in ps];assert numbers==list(range(plan['numbers'][0],plan['numbers'][1]+1)),(plan['name'],numbers)
  assert ps[0] is a and ps[-1] is b
  oldblocks=[copy.deepcopy(n) for n in selected];oldhash=[sha(canon(n)) for n in oldblocks];removed.update(selected)
  for n in selected:body.remove(n)
  for i,p in enumerate(ps):body.insert(at+i,p)
  mapped=dict(zip(numbers,ps));active=set();tables=[]
  for l,h in plan['scopes']:
   g=[mapped[n] for n in range(l,h+1)];depth={p.get(P):1 for p in g};starts={g[0].get(P)};assert not active.intersection(g);active.update(g);t=C.make_grid(body,g,depth,starts,width);C.prop(t.find(W+'tblPr'),'tblCaption',val='W21_FitchRepair_'+str(len(records))+'_'+str(l));tables.append(t)
   for tr in t.findall(W+'tr'):
    cs=tr.findall(W+'tc');assert len(cs)==2;p=next(p for p in cs[-1].iter(W+'p') if p.get(P));got=[[E.QName(x).localname for x in c.find(W+'tcPr/'+W+'tcBorders') if x.get(W+'val')=='single'] for c in cs];assert got==[['right'],['bottom'] if p is g[0] else []]
  for p in ps:
   if p not in active:C.text_format(p)
  newtops=[]
  for p in ps:
   n=top(p)
   if n not in newtops:newtops.append(n)
  assert set(newtops)==set(tables)|{p for p in ps if p not in active};assert list(body)[at:at+len(newtops)]==newtops;introduced.update(newtops)
  inverse.append((newtops,oldblocks));records.append({**plan,'old_nodes':len(selected),'new_nodes':len(newtops),'old_canonical_sha256':oldhash,'new_canonical_sha256':[sha(canon(n)) for n in newtops],'anchors':[p.get(P) for p in ps],'text_sha256':[sha(C.txt(p).encode()) for p in ps],'tables':len(tables)})
 assert [(p.get(P),C.txt(p)) for p in root.iter(W+'p') if p.get(P)]==old_all
 assert [sha(canon(n)) for n in body if n not in introduced]==[h for n,h in zip(orig_nodes,orig_canon) if n not in removed]
 y=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
 # Reverse every localized block in memory and verify exact canonical body restoration.
 for newtops,oldblocks in reversed(inverse):
  at=body.index(newtops[0]);assert list(body)[at:at+len(newtops)]==newtops
  for n in newtops:body.remove(n)
  for i,n in enumerate(oldblocks):body.insert(at+i,n)
 assert [sha(canon(n)) for n in body]==orig_canon
 with ZipFile(out,'w') as o:
  o.comment=z.comment
  for info in z.infolist():o.writestr(copy.copy(info),y if info.filename==DOC else z.read(info.filename))
 with ZipFile(out) as o:assert o.testzip() is None and all(z.read(n)==o.read(n) for n in z.namelist() if n!=DOC)
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'blocks':records,'proof_paragraphs_preserved':sum(len(r['anchors']) for r in records),'new_fitch_tables':sum(r['tables'] for r in records),'all_paragraph_ids_and_text_exact':True,'outside_nodes_canonical_exact':True,'reverse_body_canonical_exact':True,'other_zip_parts_byte_exact':True,'status':'Fitch repair candidate; subsequent structural audit and full visual check required'};(D/'native-fitch-repair-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print('blocks',len(records),'paragraphs',report['proof_paragraphs_preserved'],'tables',report['new_fitch_tables'])
