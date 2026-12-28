from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
from xml.sax.saxutils import escape
import re,copy,hashlib,json,html
d=Path('w36-42-global');src=Path('restored-root/broad-7a283dd2.docx');out=d/'w42-pilot-NOT-RELEASE.docx';sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018'
z=ZipFile(src);x=z.read('word/document.xml');W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
def catalog(zz):
 a={};scope=[];spaces=[];q=False
 for ev,p in ET.iterparse(zz.open('word/document.xml'),events=('end',),tag=W+'p'):
  i=p.get(W14+'paraId');t=''.join(v.text or '' for v in p.iter(W+'t'))
  if t=='الوصل ٤٢':q=True
  if q and t=='الوصل ٤٣':q=False
  if i:a[i]=t
  if q and t.strip():scope.append((i,t))
  if q and t and not t.strip():spaces.append((i,t))
  p.clear()
  while p.getprevious() is not None:del p.getparent()[0]
 return a,scope,spaces
b,scope,spaces=catalog(z);o,_,_=catalog(ZipFile('restored-root/source/r2.docx'));r,_,_=catalog(ZipFile('restored-root/edits/r2-reviewed.docx'))
assert len(scope)==299 and len({i for i,t in scope})==299

v1={};v2={};
for f in sorted(d.glob('w42-batch*-draft-*.txt')):
 for line in f.read_text().splitlines():
  m=re.match(r'^(\d+) ([A-F0-9]{8}) \| (.*)$',line)
  if m:
   n,id,t=int(m[1]),m[2],m[3];assert scope[n][0]==id,(n,id,scope[n]);assert id not in v1;v1[id]=t
for line in (d/'w42-v2-contextual-source-corrections.txt').read_text().splitlines():
 m=re.match(r'^(\d+) ([A-F0-9]{8}) \| (.*)$',line)
 if m:
  n,id,t=int(m[1]),m[2],m[3];assert scope[n][0]==id;v2[id]=t

R=[];unchanged={0,3,4,16,46,47,59,71,81,94,105,118,131,143,158,168,188,197,294}
for n,(id,old) in enumerate(scope):
 a=v2.get(id,v1.get(id));assert a is not None or n in unchanged,(n,id)
 if a:
  a=a.replace('تقو.م','تقوم').replace('تقدمـ','تقدم').replace('صلُوح','صلوح').replace('ما,به','ما به').replace('وبقي,من','وبقي من').replace('عينيى','عيني').replace('  ',' ')
  assert not re.search(r'فحسب|دليل مستقل|دليل زائد|الوصل ناقص|وإنما|[٠-٩][–-][٠-٩]',a),(id,a)
 R.append(dict(i=n,id=id,scope='W42',original=o.get(id),reviewed_current=r.get(id),broad=old,broad_sha=sha(old.encode()),status='local' if a and a!=old else 'retain',v1=v1.get(id),after=a if a and a!=old else None,after_sha=sha(a.encode()) if a and a!=old else None,witnesses=[]))
# Witnesses use exact broad and verified W40 local application where available; no dependency on held W39/W35 global ontology.

srcids={'524D873A':['77A20004'],'034999F6':['76E100C3'],'39A41655':['290685A0','7A41080A'],'66F99BE9':['7AC29502','7AC29503'],'10DF331B':['5B22DFB7','07EF6BC5','471F5B69'],'5DB85724':['6C677CB7','1E13832C'],'03F3F319':['5990DD9B','6E8F18E1'],'40C1B297':['68731658'],'61ED20A6':['0DDED64D'],'610A5951':['2669E581'],'72CCC13F':['627E7D73'],'5BE5B549':['471F5B69'],'1668A42A':['6C677CB7'],'476E8F49':['6E8F18E1'],'777BCDEA':['02BA5B1D'],'63978783':['0F42B9CE'],'47369005':['0DDED64D'],'133FEB15':['7D56E0E6'],'162A4140':['088D313C'],'6E15E5B3':['0DDED64D'],'5919FFBC':['0BCCC7A0'],'5574A4F0':['6C68E796'],'146E8C66':['5D70302C'],'5F533C7A':['1C44C817'],'1744058A':['15BCD819'],'2466DDF4':['51411982','38C4FFC0'],'607D5E91':['1E13832C'],'369C996F':['51411982'],'12FD8D64':['5990DD9B','3FDFCA7E'],'1BC7CA27':['508D52A9'],'3D0EB14B':['5990DD9B'],'1519629E':['1E13832C'],'6052B891':['38C4FFC0'],'08D8AD67':['508D52A9'],'09733224':['23D535F4'],'59BCEB5C':['23D535F4','627E7D73'],'2BDAD53D':['508D52A9'],'6B65C1D4':['5990DD9B','02BA5B1D'],'6827C157':['5990DD9B'],'0DCC93DC':['07EF6BC5','471F5B69','68731658','627E7D73'],'4CC2EA28':['5990DD9B','471F5B69'],'01AF1F15':['627E7D73'],'0BD6AB45':['1E13832C']}
loc={}
for nn in ['w40','w41']:
 for q in json.loads((d/(nn+'-final-ledger.json')).read_text()):loc[q['id']]=q
for row in R:
 for id in srcids.get(row['id'],[]):
  assert id in b,id
  row['witnesses'].append(dict(id=id,text=b[id],sha256=sha(b[id].encode()),version='exact broad; current verified W35/W36/W38/W39 alternatives by source-rebase guard'))
  if id in loc:
   t=loc[id]['after'] or loc[id]['broad']
   row['witnesses'].append(dict(id=id,text=t,sha256=sha(t.encode()),version='actual local W40/W41 native, source rebase required'))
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
d.joinpath('w42-all-exact.json').write_text(json.dumps([{'i':i,'id':id,'text':t,'original':o.get(id),'reviewed_current':r.get(id)} for i,(id,t) in enumerate(scope)],ensure_ascii=False,indent=2))
d.joinpath('w42-final-ledger.json').write_text(json.dumps(R,ensure_ascii=False,indent=2))

rep={'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'covered':len(R),'native':len(rows),'retained':sum(r['status']=='retain' for r in R),'holds':0,'strict_xml':True,'inverse_byte_exact':True,'other_parts_exact':True,'status':'NOT-RELEASE; source and proof/model/geometry pending full gate'}
d.joinpath('w42-pilot-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(rep)
