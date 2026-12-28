from pathlib import Path
from zipfile import ZipFile
import re,html,copy,hashlib,json
from xml.sax.saxutils import escape
from lxml import etree as ET
d=Path('w36-42-global');src=d/'w38-batch06-pilot-NOT-RELEASE.docx';out=d/'w38-comparative-native-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())=='2f480dc047cc0916b94c8f18716d604c8a669ebe3ce12e4f55961a252ff29ae0'
z=ZipFile(src);x=z.read('word/document.xml');fn=z.read('word/footnotes.xml')
rows=[]
for i,t in enumerate((d/'w38-comparative-v2.txt').read_text().splitlines()):
 if i<9: k='قديم'
 elif re.match(r'[٠-٩]+ ',t):k='خطوة'
 elif t.startswith(('اعتراض ','رد ')):k='اعتراض'
 elif t.startswith('الجواب:'):k='جواب'
 elif re.match(r'[أم][٠-٩]+:',t):k='مسلمة'
 elif t.startswith('ت') and re.match(r'ت[٠-٩]+\*:',t):k='تعريف'
 elif t.startswith('القسم '):k='فرعي'
 else:k='عنوانفرعي'
 rows.append((k,t))

WTPAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def parts(b):return [html.unescape((m[2] or b'').decode()) for m in re.finditer(WTPAT,b,re.S)]
def para(data,id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,id;return m
def setslots(p,ss):
 it=iter(ss)
 def sub(m):
  t=next(it);old=html.unescape((m[2] or b'').decode())
  if t==old:return m.group()
  if m[4]:assert not t;return m.group()
  start=m[1]
  if t and (t[0].isspace() or t[-1].isspace()) and b'xml:space=' not in start:start=start[:-1]+b' xml:space="preserve">'
  return start+escape(t).encode()+m[3]
 y=re.sub(WTPAT,sub,p,flags=re.S);assert parts(y)==ss;return y
def one(p,t):
 a=parts(p);s=['']*len(a);s[next(i for i,v in enumerate(a) if v)]=t;return setslots(p,s)
def split_at(t,markers):
 out=[];q=t
 for mk in markers:
  i=q.index(mk);out.append(q[:i]);q=q[i:]
 out.append(q);assert ''.join(out)==t;return out
initial=[]
ids=['7A38E001','7A38E002','7A38E003','7A38E004','7A38E005','7A38E006','7A38E009','7A38E007','7A38E008']
markers={3:' وتعين الموضوع',4:' ويثبت امتناع',5:' ومن ثم تتناول',6:' ويظهر في الحساب',7:' ويتهيأ فصل',8:' وتظهر ثمرة'}
for i,(k,t) in enumerate(rows[:9],1):
 id=ids[i-1];a=para(x,id).group();old=parts(a)
 ss=split_at(t,[markers[i]]) if i in markers else [t]
 assert len(old)==len(ss),(id,len(old),len(ss))
 y=setslots(a,ss)
 assert re.findall(rb'<w:footnoteReference[^>]*>',a)==re.findall(rb'<w:footnoteReference[^>]*>',y)
 initial.append((id,a,y))
tpl={'فرعي':'0B1585E8','عنوانفرعي':'0B9B6BEB','مسلمة':'6487CFFD','تعريف':'220120A9','خطوة':'53BEBEB7','نتيجة':'53BEBEB7','اعتراض':'401BB71F','جواب':'7AA9FE42'}
newp={};records=[]
for i,(k,t) in enumerate(rows[9:],10):
 id=f'7B38C{i:03X}';assert not re.search(rb'w14:paraId="'+id.encode()+rb'"',x)
 a=para(x,tpl[k]).group()
 a=re.sub(rb'w14:paraId="[^"]+"',b'w14:paraId="'+id.encode()+b'"',a,count=1)
 a=re.sub(rb'<w:pBdr>.*?</w:pBdr>',b'',a,flags=re.S)
 if k in ('فرعي','عنوانفرعي'):
  a=re.sub(rb'(<w:pPr>)',rb'\1<w:keepNext/>',a,count=1)
  a=a.replace(b'<w:keepNext/><w:keepNext',b'<w:keepNext')
 if k in ('اعتراض','جواب'):
  ss=parts(a)
  if len(ss)==2 and all(ss):
   n=t.index(':')+1
   if k=='اعتراض':n-=1
   a=setslots(a,[t[:n],t[n:]])
  else:a=one(a,t)
 else:a=one(a,t)
 assert ''.join(parts(a))==t and not re.search(rb'w:(?:footnoteReference|drawing|bookmarkStart|bookmarkEnd)',a)
 newp[i]=a;records.append({'line':i,'paraId':id,'role':k,'text_sha':sha(t.encode())})
# Native Word proof tables. The rail geometry is copied from actual scoped proof table conventions.
cap=x.index(b'w:val="W37DistinctionAndDifference"');s=x.rfind(b'<w:tbl>',0,cap);h=x[s:x.index(b'</w:tblGrid>',cap)+len(b'</w:tblGrid>')]
bot=b'<w:bottom w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
right=b'<w:right w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
nil=b'<w:top w:val="nil"/><w:left w:val="nil"/><w:insideH w:val="nil"/><w:insideV w:val="nil"/>'
rail=b'<w:tc><w:tcPr><w:tcW w:w="240" w:type="dxa"/><w:tcBorders>'+nil+bot+right+b'</w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="0" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr><w:p><w:pPr><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr></w:p></w:tc>'
prefix=b'<w:tc><w:tcPr><w:tcW w:w="10226" w:type="dxa"/><w:tcBorders>'+nil+bot+b'<w:right w:val="nil"/></w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="90" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr>'
trans=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789');steps={}
for i,(k,t) in enumerate(rows,1):
 if k in ('خطوة','نتيجة'):
  n=int(t.split(' ',1)[0].translate(trans));assert n not in steps;steps[n]=i
assert list(steps)==list(range(1,76))
groups=[
(13,16,[1,1,1,0],[True,False,False,False],'LPNonExplosion'),
(17,23,[1,1,1,1,2,2,0],[True,False,False,False,True,False,False],'LPRejection'),
(24,32,[1,1,1,2,2,2,1,0,0],[True,False,False,True,True,True,False,False,False],'LiarFixedPoints'),
(33,41,[1,1,1,2,2,2,2,1,0],[True,False,False,True,False,True,False,False,False],'Spread'),
(49,53,[1,1,1,1,0],[True,False,False,False,False],'FiniteBelief'),
(54,58,[1,2,1,1,0],[True,True,False,False,False],'Constructive'),
(59,63,[1,1,1,1,0],[True,False,False,False,False],'ExternalOpposition'),
(64,67,[1,2,2,0],[True,True,True,False],'ExternalLiar'),
(68,70,[1,1,0],[True,False,False],'TypedTruth')]
def border(c,tag,active):
 return re.sub(rb'<w:'+tag.encode()+rb'\b[^>]*/>',lambda m:m.group() if active else b'<w:'+tag.encode()+b' w:val="nil"/>',c)
tables={};skip=set();table_report=[]
for n0,n1,deps,opens,c in groups:
 assert len(deps)==len(opens)==n1-n0+1
 inds=[steps[n] for n in range(n0,n1+1)];assert inds==list(range(inds[0],inds[-1]+1))
 depmax=max(deps)
 grid=b'<w:tblGrid>'+b'<w:gridCol w:w="240"/>'*depmax+b'<w:gridCol w:w="'+str(10466-240*depmax).encode()+b'"/></w:tblGrid>'
 head=re.sub(rb'<w:tblGrid>.*?</w:tblGrid>',grid,h,flags=re.S)
 head=re.sub(rb'<w:tblCaption w:val="[^"]+"/>',b'<w:tblCaption w:val="W38Comp'+c.encode()+b'"/>',head,count=1)
 rs=[]
 for i,dep,op in zip(inds,deps,opens):
  cells=[border(rail,'bottom',op and j==dep) for j in range(1,dep+1)]
  b=re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(10466-240*dep).encode()+m[2],prefix,count=1)
  if dep<depmax:b=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+b'<w:gridSpan w:val="'+str(depmax+1-dep).encode()+b'"/>',b,count=1)
  cells.append(border(b,'bottom',op)+newp[i]+b'</w:tc>');rs.append(b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+b''.join(cells)+b'</w:tr>')
 tables[inds[0]]=head+b''.join(rs)+b'</w:tbl>';skip.update(inds[1:])
 table_report.append({'scope':c,'steps':[n0,n1],'rail_depths':deps,'opening':opens})
ins=b''.join(tables.get(i,newp[i]) for i in newp if i not in skip)
# Contiguous insertion before the next heading, preserving original native paragraphs.
s0=para(x,ids[0]).start();e=para(x,ids[-1]).end()
oldchunk=x[s0:e];body=oldchunk
for id,a,b in initial:
 assert body.count(a)==1
 body=body.replace(a,b,1)
body+=ins
y=x[:s0]+body+x[e:]
assert y[:s0]+oldchunk+y[s0+len(body):]==x
# Preserve exact footnote IDs and other formatting; source evidence is primary-source audit file.
foottexts={
182:'أرسطو، ما بعد الطبيعة، المقالة الرابعة (غاما)، الفصل الثالث 1005b19–20، والفصل الرابع 1006a11–1006b34؛ في امتناع النقيضين مع حفظ الجهة وفي شرط دلالة خطاب المناظر على معنى معين.',
183:'غراهام بريست، منطق المفارقة (The Logic of Paradox)، Journal of Philosophical Logic 8، 1979، القسم الثالث، §§ 3–7، ص٢٢٦–٢٢٨؛ وما السيئ في التناقضات؟ (What Is So Bad About Contradictions?)، 1998، ص٤١٢–٤١٤، في القيم الأربع ومعيار القبول.',
184:'غراهام بريست، ما السيئ في التناقضات؟ (What Is So Bad About Contradictions?)، 1998، ص٤٢١–٤٢٢ في الاعتقاد والصدق، وص٤٢٤–٤٢٦ في التمييز بين فعل الرد وإثبات النفي.',
185:'غراهام بريست، منطق المفارقة (The Logic of Paradox)، 1979، القسم الثاني، § 7، ص٢٢٥؛ وما السيئ في التناقضات؟ (What Is So Bad About Contradictions?)، 1998، ص٤١٥، وص٤٢١، وحاشية ٦ في الاستدلال بالصدق والخلو.',
186:'لويتسن براور، عدم وثوق المبادئ المنطقية (De onbetrouwbaarheid der logische principes)، 1908، ص١٥٦–١٥٧ من الأصل الهولندي؛ ترجمة فان آتن وسوندهولم الإنجليزية ص٢٧–٣٠، في امتناع اجتماع الإتمام وإثبات الامتناع والتمييز بينه وبين تعميم مبدأ الثالث المرفوع.',
187:'غراهام بريست، ما السيئ في التناقضات؟ (What Is So Bad About Contradictions?)، 1998، ص٤١٥ وحاشية ٦؛ وتناقضات الحركة (Inconsistencies in Motion)، American Philosophical Quarterly 22، 1985، القسمان الرابع والخامس، ص٣٤١–٣٤٣، في مبدأ الانتشار وتوزيع علامة الصدق على مواقع من جوار الزمن.'}
fny=fn;newnotes=[]
for id,t in foottexts.items():
 m=re.search(rb'<w:footnote\b[^>]*w:id="'+str(id).encode()+rb'"[^>]*>.*?</w:footnote>',fny,re.S);assert m
 q=m.group();a=parts(q);ss=['']*len(a);first=next(i for i,v in enumerate(a) if v.strip());ss[0]=a[0] if not a[0].strip() else '';ss[first]=t
 q2=setslots(q,ss);fny=fny[:m.start()]+q2+fny[m.end():]
 newnotes.append((id,q,q2))
fback=fny
for id,a,b in reversed(newnotes):assert fback.count(b)==1;fback=fback.replace(b,a,1)
assert fback==fn
# Global strict XML, uniqueness, unchanged original IDs, every inserted text, and geometry invariants.
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
rr=ET.fromstring(y);ff=ET.fromstring(fny)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n not in ('word/document.xml','word/footnotes.xml'):ET.fromstring(z.read(n))
ids={};dups=[]
for p in rr.iter(W+'p'):
 i=p.get(W14+'paraId')
 if i:
  if i in ids:dups.append(i)
  ids[i]=p
newids=[a['paraId'] for a in records]
assert not set(newids)&set(re.findall(rb'w14:paraId="([^"]+)"',x)) # new IDs individually checked already
for a in records:
 i=a['paraId'];assert i not in dups
 t=''.join(q.text or '' for q in ids[i].iter(W+'t'));assert sha(t.encode())==a['text_sha'],i
for i,(id,_,b) in enumerate(initial,1):
 assert ''.join(q.text or '' for q in ids[id].iter(W+'t'))==rows[i-1][1]
for t in rr.iter(W+'tbl'):
 c=t.find(W+'tblPr/'+W+'tblCaption')
 if c is None or not c.get(W+'val','').startswith('W38Comp'):continue
 for tr in t.findall(W+'tr'):
  cs=tr.findall(W+'tc')
  assert sum(int(tc.find(W+'tcPr/'+W+'tcW').get(W+'w')) for tc in cs)==10466
assert sum(1 for t in rr.iter(W+'tbl') if (c:=t.find(W+'tblPr/'+W+'tblCaption')) is not None and c.get(W+'val','').startswith('W38Comp'))==len(groups)
assert sorted(int(n.get(W+'id')) for n in rr.iter(W+'footnoteReference') if int(n.get(W+'id')) in foottexts)==[182,183,184,185,186,187]
del rr,ff,ids
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else fny if i.filename=='word/footnotes.xml' else z.read(i.filename))
with ZipFile(out) as w:
 assert w.testzip() is None and all(w.read(i)==z.read(i) for i in z.namelist() if i not in ('word/document.xml','word/footnotes.xml'))
report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'old_anchor_replacements':9,'inserted_native_paragraphs':len(records),'native_proof_tables':len(groups),'records':records,'tables':table_report,'footnotes':[x[0] for x in newnotes],'strict_all_xml_wellformed':True,'inverse_document_xml_byte_exact':True,'inverse_footnotes_xml_byte_exact':True,'other_parts_exact':True,'visual':'pending','held_original_count':19}
(d/'w38-comparative-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report['candidate_sha256'],len(records),len(groups))
