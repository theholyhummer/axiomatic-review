from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as C
import hashlib,json,copy,re
D=Path(__file__).parent;src=D/'w14-16-native-insertion-pilot.docx';out=D/'w14-16-native-fitch-candidate.docx';W,P=C.W,C.P;DOC='word/document.xml';sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda n:E.tostring(n,method='c14n',exclusive=True)
# Each block uses exact original anchor; inclusive intervals contain live assumptions, excluding discharge rows.
plans=[
 {'name':'W15 الدور','first':'5AE2AD77','last':'28019BE9','numbers':(83,88),'scopes':[(83,88)],'why':'فرض الدور ثم رد التقدم المتبادل في ٨٨، وتخرج التطبيقات ٨٩ فما بعد عن هذا الفرض'},
 {'name':'W15 اجتماع الشرطيتين','first':'33801A9F','last':'28412477','numbers':(97,105),'scopes':[(97,105)],'why':'فرض امتناع اجتماعهما، اختبار شقيه حتى رد الفرض ثم النتيجة ١٠٦ خارج السكة'},
 {'name':'W15 عموم القسمة','first':'7A0770B5','last':'698462EA','numbers':(115,119),'scopes':[(115,119)],'why':'فرض تخصيص القسمة بالطبيعي ورد خروج غير الطبيعي ثم ١٢٠ نتيجة خارجة'},
 {'name':'W15 برهان تعريف الظهور التحصيلي','first':'0F66F7A5','last':'6ED3977A','numbers':(22,24),'scopes':[(22,24)],'why':'فرض تمام المعقول مع رفع المأخوذ، ثم رد فرض التمام وخروج النتيجة ٢٥'},
 {'name':'W16 العلة المعرفية','first':'511267CA','last':'7465336D','numbers':(63,70),'scopes':[(66,69)],'why':'٦٣–٦٥ تعيين الخبرة و٦٦ فرض الاستلزام العيني و٦٩ الخلف؛ ٧٠ حكم مستقل في الأثرين فلا سكة فيه'},
 {'name':'W16 الإمكان الوجودي والفقري','first':'546A30E1','last':'0241212F','numbers':(101,109),'scopes':[(101,102),(103,104),(106,107),(108,109)],'why':'أربعة فروض شقيقة لا فرض مستمر؛ ١٠٥ نتيجة عامة قبل فرض ١٠٦ ثم ١١٠ نتيجة خارجة'},
 {'name':'W16 ضبط اللفظ ١','first':'63F7A92B','last':'3D7EC992','numbers':(1,6),'scopes':[(1,6)],'why':'فرض اتحاد الحكم باختلاف الجهة، ويرد في ٦ وتخرج نتيجة ٧'},
 {'name':'W16 ضبط اللفظ ٢','first':'792AC2F7','last':'6FBEE540','numbers':(8,20),'scopes':[(8,10)],'why':'فرض تعميم الحكم الجزئي، ويرد في ١٠؛ ١١–٢٠ قضايا مثبتة مستقلة وليست تحت الفرض'},
 {'name':'W16 ضبط اللفظ ٣','first':'096DAFE1','last':'4D94F4B0','numbers':(21,29),'scopes':[(21,29)],'why':'فرض إطلاق اللفظ مع رفع تعين الموضوع، يفضي إلى الخلف في ٢٩ ثم النتيجة خارجة في ٣٠ و٣١'}]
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
   g=[mapped[n] for n in range(l,h+1)];depth={p.get(P):1 for p in g};starts={g[0].get(P)};assert not active.intersection(g);active.update(g);t=C.make_grid(body,g,depth,starts,width);C.prop(t.find(W+'tblPr'),'tblCaption',val='W14_16_FitchRepair_'+str(len(records))+'_'+str(l));tables.append(t)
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
