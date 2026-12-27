from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import copy,json,hashlib
D=Path('w22-recovery/quarantine');src=D/'w22-native-quarantine-pilot.docx';out=D/'visual.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
with ZipFile(src) as z:
 r=E.fromstring(z.read('word/document.xml'));b=r.find(W+'body'); start=next(n for n in b if any(p.get(A)=='6F59C7AC' for p in n.iter(W+'p')));end=next(n for n in b if any(p.get(A)=='7D9866C9' for p in n.iter(W+'p')));a=b.index(start);e=b.index(end); keep=list(b)[a:e+1];sec=b.find(W+'sectPr');assert sec is not None
 for n in list(b):
  if n not in keep and n is not sec:b.remove(n)
 ids=[p.get(A) for p in b.iter(W+'p') if p.get(A) and ''.join(x.text or '' for x in p.iter(W+'t')).strip()];assert len(ids)==588
 with ZipFile(out,'w') as o:
  o.comment=z.comment
  for i in z.infolist():o.writestr(copy.copy(i),E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True) if i.filename=='word/document.xml' else z.read(i.filename))
 print('scope',len(ids),'sha',hashlib.sha256(out.read_bytes()).hexdigest())
