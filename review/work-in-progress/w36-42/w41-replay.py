from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
from xml.sax.saxutils import escape
import re,copy,hashlib,json,html
d=Path('w36-42-global');src=Path('restored-root/broad-7a283dd2.docx');out=d/'w41-pilot-NOT-RELEASE.docx';sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018'
z=ZipFile(src);x=z.read('word/document.xml');W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
def catalog(zz):
 a={};scope=[];spaces=[];q=False
 for ev,p in ET.iterparse(zz.open('word/document.xml'),events=('end',),tag=W+'p'):
  i=p.get(W14+'paraId');t=''.join(v.text or '' for v in p.iter(W+'t'))
  if t=='الوصل ٤١':q=True
  if q and t=='الوصل ٤٢':q=False
  if i:a[i]=t
  if q and t.strip():scope.append((i,t))
  if q and t and not t.strip():spaces.append((i,t))
  p.clear()
  while p.getprevious() is not None:del p.getparent()[0]
 return a,scope,spaces
b,scope,spaces=catalog(z);o,_,_=catalog(ZipFile('restored-root/source/r2.docx'));r,_,_=catalog(ZipFile('restored-root/edits/r2-reviewed.docx'))
assert len(scope)==209 and len({i for i,t in scope})==209

v1={};v2={};
for f in sorted(d.glob('w41-batch*-draft-*.txt')):
 for line in f.read_text().splitlines():
  m=re.match(r'^(\d+) ([A-F0-9]{8}) \| (.*)$',line)
  if m:
   n,id,t=int(m[1]),m[2],m[3];assert scope[n][0]==id,(n,id,scope[n]);assert id not in v1;v1[id]=t
for line in (d/'w41-v2-contextual-source-corrections.txt').read_text().splitlines():
 m=re.match(r'^(\d+) ([A-F0-9]{8}) \| (.*)$',line)
 if m:
  n,id,t=int(m[1]),m[2],m[3];assert scope[n][0]==id;v2[id]=t
v2.update({'77FFA311':v1['77FFA311'].replace('الرياضيات لا موضوع لها من الكليات الموجودة، وإنما موضوعها تعميم عبارات عن الجزئيات','موضوع الرياضيات تعميم عبارات عن الجزئيات مع نفي وجود الكليات'),'356C7D27':'القسم السادس في الضرورة البنيوية ومناط لزوم الاصطلاح'})
R=[];unchanged={0,2,6,20,43,44,59,67,76,89,110,121,133,145,154,165,207}
for n,(id,old) in enumerate(scope):
 a=v2.get(id,v1.get(id));assert a is not None or n in unchanged,(n,id)
 if a:
  a=a.replace('تقو.م','تقوم').replace('تقدمـ','تقدم').replace('  ',' ')
  assert not re.search(r'فحسب|دليل مستقل|دليل زائد|الوصل ناقص|وإنما|[٠-٩][–-][٠-٩]',a),(id,a)
 R.append(dict(i=n,id=id,scope='W41',original=o.get(id),reviewed_current=r.get(id),broad=old,broad_sha=sha(old.encode()),status='local' if a and a!=old else 'retain',v1=v1.get(id),after=a if a and a!=old else None,after_sha=sha(a.encode()) if a and a!=old else None,witnesses=[]))
# Witnesses use exact broad and verified W40 local application where available; no dependency on held W39/W35 global ontology.
srcids={'2280F8F0':['77A20004'],'48DAC49C':['76E100C3'],'0BB58212':['290685A0','7A41080A'],'4D4BA782':['7AC29502','7AC29503'],'6A65FE31':['51411982'],'65D58114':['6C677CB7','1E13832C'],'4AC5CFF4':['7A41080A','30D7FE28'],'21C7AEDD':['23D535F4'],'048C2B5B':['627E7D73'],'1067F816':['4A73971F','7F375575'],'7B4B8AB8':['51899ABE'],'1C15B63F':['7F375575'],'6D278139':['7CFDB457','270F3BE8'],'759666FC':['471F5B69'],'25F9BBDF':['6C677CB7'],'78A92A42':['51411982'],'0CC7146D':['13B47123'],'4C67432F':['7CFDB457'],'308934A5':['0DDED64D'],'1AB57E3A':['0447EE5C'],'3FB83A35':['6C68E796'],'199DD381':['56A97220'],'56C7C3F1':['2126DC6B'],'417B2A7F':['178EAB68'],'2CBEC810':['76E100C3'],'528B7151':['4E5EED54','7463184A'],'4A871654':['2AC39711','7463184A'],'3B706F8E':['23D535F4'],'77FFA311':['2669E581'],'4C470CA0':['23D535F4'],'45579B02':['293AE568'],'276BC5D9':['4A73971F','7F375575','23D535F4'],'6C91E661':['4A73971F'],'7A18308E':['3FDFCA7E'],'0D0BB026':['23D535F4'],'6F5BA1EC':['7463184A'],'5B7370F9':['23D535F4'],'07EE6F9E':['270F3BE8'],'613CC09C':['627E7D73']}
local40={q['id']:q for q in json.loads((d/'w40-final-ledger.json').read_text())}
for row in R:
 for id in srcids.get(row['id'],[]):
  assert id in b,id
  row['witnesses'].append(dict(id=id,text=b[id],sha256=sha(b[id].encode()),version='exact broad'))
  if id in local40:
   t=local40[id]['after'] or local40[id]['broad']
   row['witnesses'].append(dict(id=id,text=t,sha256=sha(t.encode()),version='W40 exact final native 854e6c160ae135fb8822f7c75f59585e9b8bee3207ed58f4ab6cb8323e61e578'))
WTPAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def parts(q):return [html.unescape((m[2] or b'').decode()) for m in re.finditer(WTPAT,q,re.S)]
rows={r['id']:r for r in R if r['status']=='local'};edits={}
idpat=b'|'.join(k.encode() for k in rows);P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+idpat+rb')"[^>]*>.*?</w:p>',re.S)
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
 yy=re.sub(WTPAT,sub,old,flags=re.S);assert ''.join(parts(yy))==row['after'];edits[id]=(old,yy);return yy
y=P.sub(edit,x);assert set(edits)==set(rows)
assert P.sub(lambda m:edits[m[1].decode()][0] if m.group()==edits[m[1].decode()][1] else (_ for _ in ()).throw(ValueError('inverse mismatch')),y)==x
ET.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
d.joinpath('w41-all-exact.json').write_text(json.dumps([{'i':i,'id':id,'text':t,'original':o.get(id),'reviewed_current':r.get(id)} for i,(id,t) in enumerate(scope)],ensure_ascii=False,indent=2))
d.joinpath('w41-final-ledger.json').write_text(json.dumps(R,ensure_ascii=False,indent=2))

rep={'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'covered':len(R),'native':len(rows),'retained':sum(r['status']=='retain' for r in R),'holds':0,'strict_xml':True,'inverse_byte_exact':True,'other_parts_exact':True,'status':'NOT-RELEASE; source and proof/model/geometry pending full gate'}
d.joinpath('w41-pilot-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(rep)
