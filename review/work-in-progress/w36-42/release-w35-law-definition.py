from pathlib import Path
from zipfile import ZipFile
import re,copy,hashlib,json,html
from xml.sax.saxutils import escape
from lxml import etree as ET
d=Path('w36-42-global');sha=lambda b:hashlib.sha256(b).hexdigest()
w35=Path('w31-35-recovery/w35-b06-native.docx');assert sha(w35.read_bytes())=='5753c9b032e6d4d526808fd1cf59268a1d4fbbb2a92f91eddb59cf2a6de7a791'
p=ZipFile(w35).read('word/document.xml')
WTPAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def para(x,id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',x,re.S);assert m,id;return m
def parts(x):return [html.unescape((m[2] or b'').decode()) for m in re.finditer(WTPAT,x,re.S)]
wt=''.join(parts(para(p,'31CAD4B1').group()));assert sha(wt.encode())=='fe18664c3d7add372eba3b7050b7c8db49a626023a7be2972c9357247120806f'
jobs=[
('w39-final-visual-pilot-NOT-RELEASE.docx','w39-law-definition-final-pilot-NOT-RELEASE.docx','58AE7CCF','ت١٤: قانون الظهور النسبة اللازمة بين النمط بالقوة في جهة القبول وظهوره بالفعل في جهة الظهور (الوصل ٣٥، ت١١*).'),
('w40-rails-pilot-NOT-RELEASE.docx','w40-law-definition-pilot-NOT-RELEASE.docx','05142BBF','ت٦: قانون الظهور النسبة اللازمة بين النمط بالقوة في جهة القبول وظهوره بالفعل في جهة الظهور (الوصل ٣٥، ت١١*).')]
rep=[];mod=[]
for s,o,id,text in jobs:
 src=d/s;out=d/o;z=ZipFile(src);x=z.read('word/document.xml');m=para(x,id);old=m.group();ss=parts(old);new=['']*len(ss);new[next(i for i,t in enumerate(ss) if t)]=text;it=iter(new)
 def sub(t):
  v=next(it);oo=html.unescape((t[2] or b'').decode())
  if v==oo:return t.group()
  if t[4]:assert not v;return t.group()
  q=t[1]
  if v and (v[0].isspace() or v[-1].isspace()) and b'xml:space=' not in q:q=q[:-1]+b' xml:space="preserve">'
  return q+escape(v).encode()+t[3]
 yy=re.sub(WTPAT,sub,old,flags=re.S);assert ''.join(parts(yy))==text
 y=x[:m.start()]+yy+x[m.end():];assert y[:m.start()]+old+y[m.start()+len(yy):]==x
 ET.fromstring(y)
 for n in z.namelist():
  if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
 with ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
 with ZipFile(out) as w:assert w.testzip() is None and all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 rep.append({'scope':s[:3],'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'anchor':id,'old':' '.join(ss),'old_text_sha':sha(''.join(ss).encode()),'new_text':text,'new_sha':sha(text.encode()),'witness':{'id':'31CAD4B1','source_sha':sha(w35.read_bytes()),'text':wt,'text_sha':sha(wt.encode())},'reason':'Actual proved conditional constitutive definition in W35; not the existential law theorem or universal claim.', 'inverse_byte_exact':True,'strict_xml':True,'other_parts_exact':True})
 mod.append(dict(anchor=id,version='native-law-delta',text=text))
(d/'w39-w40-law-definition-delta-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2))
(d/'w39-w40-law-definition-model-input.json').write_text(json.dumps(mod,ensure_ascii=False,indent=2))
for r in rep:print(r['scope'],r['candidate_sha'],r['new_sha'])
