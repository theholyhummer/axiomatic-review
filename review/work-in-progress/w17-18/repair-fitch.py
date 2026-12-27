from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as C
import hashlib,json,copy,re
D=Path(__file__).parent;src=D/'w17-18-native-insertion-pilot.docx';out=D/'w17-18-native-fitch-candidate.docx';W,P=C.W,C.P;DOC='word/document.xml';sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda n:E.tostring(n,method='c14n',exclusive=True)
# Each block uses exact original anchor; inclusive intervals contain live assumptions, excluding discharge rows.
plans=[
 {'name':'W17 تحقق فعل الظهور','first':'2119930D','last':'2FB7B971','numbers':(19,27),'scopes':[(19,27),(21,22),(24,24),(25,25),(26,26)],'why':'١٩ فرض موضوع؛ ٢١ شق السلب وتخرج نتيجته في ٢٣، ثم ٢٤ و٢٥ و٢٦ فروض شقيقة داخل موضوع البحث، ٢٧ يغلق الفصل و٢٨ نتيجة خارجة'},
 {'name':'W18 سلب الاستعداد','first':'212AEB62','last':'29B34E6F','numbers':(50,53),'scopes':[(50,51),(52,53)],'why':'فرض ثبوت عين المسلوب في ٥٠ وردّه في ٥١، ثم الشق السالب ٥٢ و٥٣ مستقل؛ النتيجة ٥٤ خارج الفرضين'}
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
  depth={p.get(P):sum(l<=n<=h for l,h in plan['scopes']) for n,p in mapped.items()}
  starts={mapped[l].get(P) for l,h in plan['scopes']}
  assert min(depth.values())>=1
  g=ps;active.update(g);t=C.make_grid(body,g,depth,starts,width);C.prop(t.find(W+'tblPr'),'tblCaption',val='W17_18_FitchRepair_'+str(len(records)));tables.append(t)
  trs=t.findall(W+'tr');md=max(depth.values())
  for i,(p,tr) in enumerate(zip(g,trs)):
   k=p.get(P);d=depth[k]
   if i and k in starts and d<=depth[g[i-1].get(P)]:
    gap=E.Element(W+'tr');pr=C.sub(gap,'trPr');C.sub(pr,'cantSplit')
    for j in range(d-1):C.empty_cell(gap,240,active={'right'})
    C.empty_cell(gap,width-240*(d-1),md-(d-1)+1);t.insert(t.index(tr),gap)
   cs=tr.findall(W+'tc');assert len(cs)==d+1
   got=[[E.QName(x).localname for x in c.find(W+'tcPr/'+W+'tcBorders') if x.get(W+'val')=='single'] for c in cs];assert got==[['right']]*d+[['bottom'] if k in starts else []]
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
