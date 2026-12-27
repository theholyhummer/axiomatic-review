from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import hashlib,re,copy,json
D=Path('w23-25-recovery');src=D/'w25-native-local-candidate.docx';out=D/'w25-native-layout-candidate.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';h=lambda b:hashlib.sha256(b).hexdigest()
b=json.load(open(D/'w25-broad.json'));ids=[k for k,t in b.items() if re.match(r'^(اعتراض [أ-ي]:|القسم |ملحق الاعتراضات|تنبيهات$|المسلمات[:：]|التعريفات[:：]|ملحوظة$|البرهان$|إشارة )',t)]
r=json.load(open(D/'w25-native-fitch-report.json'));ids+=r['opening_anchors'];ids=list(dict.fromkeys(ids))
with ZipFile(src) as z:
 x=z.read('word/document.xml');P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode() for k in ids)+rb')"[^>]*>.*?</w:p>',re.S);matches=list(P.finditer(x));assert len(matches)==len(ids)
 oldnew=[]
 def patch(m):
  p=m.group();k=m[1].decode();e=re.search(rb'<w:pPr(?:\s[^>]*?)?>.*?</w:pPr>',p,re.S)
  if not e:return p
  q=e.group();v=re.search(rb'<w:keepNext(?:\s[^>]*?)?\s*/>',q)
  if v:new=q[:v.start()]+b'<w:keepNext w:val="1"/>'+q[v.end():]
  else:
   # pStyle must precede keepNext; insert after pStyle if present.
   style=re.search(rb'<w:pStyle\b[^>]*/>',q)
   i=style.end() if style else q.index(b'>')+1
   new=q[:i]+b'<w:keepNext w:val="1"/>'+q[i:]
  y=p[:e.start()]+new+p[e.end():]
  if y!=p:oldnew.append((k,p,y))
  return y
 y=P.sub(patch,x);i={k:(a,b) for k,a,b in oldnew}
 assert P.sub(lambda m:i[m[1].decode()][0] if m[1].decode() in i else m.group(),y)==x
 with ZipFile(out,'w') as o:
  for info in z.infolist():o.writestr(copy.copy(info),y if info.filename=='word/document.xml' else z.read(info.filename))
 with ZipFile(out) as o:assert o.testzip() is None and all(z.read(n)==o.read(n) for n in z.namelist() if n!='word/document.xml')
 (D/'w25-layout-report.json').write_text(json.dumps({'base_sha256':h(src.read_bytes()),'candidate_sha256':h(out.read_bytes()),'keepNext_original_nodes':len(oldnew),'anchors':[k for k,_,_ in oldnew],'exact_reverse_document_xml':True,'outside_zip_parts_exact':True},indent=1))
 print(len(oldnew),h(out.read_bytes()))
