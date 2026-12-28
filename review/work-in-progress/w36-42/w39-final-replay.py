from pathlib import Path
from zipfile import ZipFile
import re,copy,hashlib,json,html
from xml.sax.saxutils import escape
from lxml import etree as ET
d=Path('w36-42-global');src=Path('restored-root/broad-7a283dd2.docx');out=d/'w39-recovered-all-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018'
z=ZipFile(src);x=z.read('word/document.xml');W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
orig=ZipFile('restored-root/source/r2.docx');rev=ZipFile('restored-root/edits/r2-reviewed.docx')
def catalog(zz):
 a={};scope=[];q=False;spaces=[]
 for ev,p in ET.iterparse(zz.open('word/document.xml'),events=('end',),tag=W+'p'):
  id=p.get(W14+'paraId');t=''.join(v.text or '' for v in p.iter(W+'t'))
  if t=='الوصل ٣٩':q=True
  if q and t=='الوصل ٤٠':q=False
  if id:a[id]=t
  if q and t.strip():scope.append((id,t))
  if q and t and not t.strip():spaces.append((id,t))
  p.clear()
  while p.getprevious() is not None:del p.getparent()[0]
 return a,scope,spaces
b,scope,spaces=catalog(z);o,_,_=catalog(orig);r,_,_=catalog(rev)
assert len(scope)==337 and len({id for id,t in scope})==337
data=json.load(open(d/'batch01-w39-00-41.json'))
for row in data:assert row['id']==scope[row['i']][0] and row['broad']==scope[row['i']][1]
for name in ['w39-batch02-recovery-draft-42-96.txt','w39-batch03-recovery-draft-97-138.txt','w39-batch04-recovery-draft-139-198.txt','w39-batch05-recovery-draft-199-237.txt','w39-batch06-recovery-draft-238-275.txt','w39-batch07-recovery-draft-276-336.txt']:
 for line in (d/name).read_text().splitlines():
  if not re.match(r'^[AHR]\|',line):continue
  action,i,id,t=line.split('|',3);i=int(i);id=id[:8];assert scope[i][0]==id,(i,id,scope[i][0])
  old=b[id];status={'A':'local','H':'hold','R':'retain'}[action]
  # Preserve a full source/old guard. Draft source role notes remain in the source files.
  data.append(dict(i=i,id=id,scope='W39',original=o.get(id),reviewed_current=r.get(id),broad=old,broad_sha=sha(old.encode()),status=status,after=t if action=='A' else None,after_sha=sha(t.encode()) if action=='A' else None,reason=t if action!='A' else 'Recovery draft reread against actual broad and reviewed; source role in '+name,witnesses=[],draft_source=name))
assert [r['i'] for r in data]==list(range(337))
# Contextual second review of new proofs, without altering author outcomes.
replacement={
'7CDD1244':'يقوم الحد الماهوي على دراسة الأنماط من جهة الهوية الكلية المحفوظة في التعقل. وثبات الحد للماهية الآنية يقتضي امتناع انقلاب محمولها إلى نقيضه في عين جهة الحمل.',
'4A7665A0':'٧٤ فقانون عدم التناقض قيد لازم للفعل الذهني في تثبيت الحد. والحكم على السيلان يتناول المأخوذ من جهة تعين الموضوع والمحمول اللذين يقع بينهما الإسناد بحسب ٧٣؛ فيمتنع انقلاب عين المحمول الذي به تحدد المعقول في عين جهة أخذه.',
'195303E9':'١٢٣ لنأخذ وصف تغير متحققا من جهة اختلاف حال مأخوذ بين وقتين. وفي تقدير ذي جهة قيام بالنفس نأخذ الموصوف بالتغير من جهة قيامه في كل مورد بنفسه بحسب ١١٨؛ وفي تقدير ذي جهة قيام بالغير نأخذ الوصف نفسه من جهة قيامه في الموضوع بحسب ١٢٠. فتظل مادة اختلاف الحال محفوظة في التقديرين، وتختلف الجهة التي أخذ منها القيام. فينتفي استلزام اختلاف الحال سلب أحد شقي القيام بعينه. ولا يثبت من هذا التقدير أن المأخوذ عين عينية محفوظة بالعدد عبر أزمنة التغير.',
 '4A6F83DF':'الجواب: تعين مفهوم في العقل يجعله صالحا لتناول الحكم بحسب القضية ١٥، ت٤*. وقد أخذ في تلك القضية في الخطوة ٥ مفهوم مستتبع لاجتماع المتناقضين في عين الجهة؛ فلو اقتضى حضور معناه تحقق مصداقه الخارجي وقع المحال في الخطوة ٧. فرد عموم الملازمة بين تعين المفهوم والانطباق الخارجي في الخطوة ٨.',
 '398E8CA9':'الجواب: السيلان من حيث وقوعه مرجع لما أدرك منه في باب الظهور؛ والطرف المباشر للمدرك هو ما ظهر منه على حد معين بحسب ت١٧. فالحد الذي انتزعه العقل يتناول المأخوذ من هذا الطريق؛ وقد ثبت في ٢٦ تعين الظهور في مادة تحفظ المعقول من جهة حده. وإذا أريد بذات السيلان تمام ما به تحققه باختلاف جهات ظهوره، فقد taken في الاعتراض إحاطة بتمام السيلان تتجاوز جهة الطرف المباشر. وقد تميز الحد الذي قام به الإدراك من تلك الإحاطة في ٢٠.'.replace('taken','أخذت'),
 '1D6F7CD7':'الجواب: إمكان تحقق ما يتناوله المفهوم من جهة الظهور يتعلق بإمكان حصول ذلك الظهور، ومن ثبوت هذا الحكم لا يستخرج جواز ثبوت عين المحمول الذي به تعين الحد وسلبه في نفس جهة التحديد. وقد اجتمع الحد وشرط المنع وتحقق الظهور في الشاهد المذكور في ٨٩. وإذا تناول الحكم بإمكان شيء من جهة حده عدم استتباع معناه للمحال، تعلق هذا الحكم بمادة ما أخذ من المحمولات وحفظ مقتضى تحديدها.',
 '2E8FD0B0':'١٣١ لو ثبت للعرض اللازم قيامه بموضوعه من حيث وجوده، وثبت له في عين تلك الجهة وصف الجوهر القائم بنفسه،- لثبت افتقاره إلى الموضوع وانتفى افتقاره إليه بم١.'.replace('،-','،'),
}
for row in data:
 if row['id'] in replacement:
  row['v1_after']=row['after'];row['after']=replacement[row['id']];row['after_sha']=sha(row['after'].encode());row['reason']+='؛ مراجعة ثانية تخص جهة المنطوق وتدقيق وظيفة الشاهد.'
# Record exact source locks for current proof (actual broad; external updated W38/W34/W33 sources are in draft notes).
sourceids={'6500234A':['6C677CB7'],'2A7DE602':['241C0007'],'3AEDB52A':['7623C847'],'4AC6B292':['7445F14F','79FA8938'],'44FD28E0':[],'48B01030':['636CD2F6','60E61715'],'66DA9DD0':['636CD2F6'],'4DA5943E':['76F2494F'],'195303E9':['636CD2F6','76F2494F'],'0F9199DF':['6857D9CC'],'4A6F83DF':['5D409765','009AA8FB','73EE3B20','155F2E64'],'0F30C40E':['3744CADC','508D52A9'],'3909429A':['508D52A9'],'44F9D7DB':['469BFACF'],'18F42C8E':['0F7E7472'],'1AF0096F':['6AF7A2FB','79FA8938'],'734C27D7':['6AF7A2FB']}
for row in data:
 for id in sourceids.get(row['id'],[]):
  assert id in b
  row['witnesses'].append({'id':id,'text':b[id],'sha256':sha(b[id].encode()),'scope':'exact broad baseline; where updated source native explicitly noted in draft, verify actual newer source in root merge'})
WTPAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def parts(q):return [html.unescape((m[2] or b'').decode()) for m in re.finditer(WTPAT,q,re.S)]
rows={r['id']:r for r in data if r['status']=='local'};edits={};idpat=b'|'.join(k.encode() for k in rows)
P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+idpat+rb')"[^>]*>.*?</w:p>',re.S)
def edit(m):
 id=m[1].decode();row=rows[id];old=m.group();assert id not in edits
 assert ''.join(parts(old))==row['broad']
 assert not re.search(rb'w:(?:drawing|pict|footnoteReference|hyperlink)|m:oMath',old),id
 ss=parts(old);new=['']*len(ss);k=next(i for i,s in enumerate(ss) if s);new[k]=row['after']
 if row['after'].startswith('اعتراض ') and ':' in row['after'] and len(ss)>k+1 and ss[k+1]:
  i=row['after'].index(':');new[k]=row['after'][:i];new[k+1]=row['after'][i:]
 it=iter(new)
 def sub(t):
  v=next(it);oo=html.unescape((t[2] or b'').decode())
  if v==oo:return t.group()
  if t[4]:assert not v;return t.group()
  start=t[1]
  if v and (v[0].isspace() or v[-1].isspace()) and b'xml:space=' not in start:start=start[:-1]+b' xml:space="preserve">'
  return start+escape(v).encode()+t[3]
 yy=re.sub(WTPAT,sub,old,flags=re.S);assert ''.join(parts(yy))==row['after'];edits[id]=(old,yy)
 return yy
y=P.sub(edit,x);assert set(edits)==set(rows)
assert P.sub(lambda m:edits[m[1].decode()][0] if m.group()==edits[m[1].decode()][1] else (_ for _ in ()).throw(ValueError('inverse mismatch')),y)==x
ET.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
d.joinpath('w39-recovered-all-ledger.json').write_text(json.dumps(data,ensure_ascii=False,indent=2))
d.joinpath('w39-all-exact.json').write_text(json.dumps([{'i':i,'id':id,'text':t,'original':o.get(id),'reviewed_current':r.get(id)} for i,(id,t) in enumerate(scope)],ensure_ascii=False,indent=2))
rep={'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'scope_meaningful':len(scope),'whitespace_only':len(spaces),'covered':len(data),'native':len(rows),'retained':sum(r['status']=='retain' for r in data),'holds':sum(r['status']=='hold' for r in data),'strict_xml':True,'inverse_byte_exact':True,'other_parts_exact':True,'status':'NOT-RELEASE','source_dependency_guard':'W38 final candidate and W33/W34 native to be merged first; local W39 scope only'}
d.joinpath('w39-recovered-all-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(rep)
