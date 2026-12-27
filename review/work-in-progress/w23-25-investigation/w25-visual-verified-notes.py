from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import copy,json,hashlib
D=Path('w23-25-recovery');src=D/'w25-native-layout-candidate.docx';out=D/'w25-visual-notes.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';h=lambda b:hashlib.sha256(b).hexdigest()
with ZipFile(src) as z:
 r=E.fromstring(z.read('word/document.xml'));f=E.fromstring(z.read('word/footnotes.xml'));b=r.find(W+'body');start=next(n for n in b if any(p.get(A)=='54C558E0' for p in n.iter(W+'p')));end=next(n for n in b if any(p.get(A)=='5FC88AC7' for p in n.iter(W+'p')));keep=list(b)[b.index(start):b.index(end)+1];sec=b.find(W+'sectPr')
 for n in list(b):
  if n not in keep and n is not sec:b.remove(n)
 refs=list(r.iter(W+'footnoteReference'));assert [n.get(W+'id') for n in refs]==['176'];mapping={'176':'1'}
 for n in refs:n.set(W+'id',mapping[n.get(W+'id')])
 for n in list(f):
  id=n.get(W+'id');
  if id in mapping:n.set(W+'id',mapping[id])
  elif id not in ('-1','0'):f.remove(n)
 assert [n.get(W+'id') for n in f if n.get(W+'id') not in ('-1','0')]==['1'];assert len([p for p in b.iter(W+'p') if p.get(A) and ''.join(t.text or '' for t in p.iter(W+'t')).strip()])==249
 with ZipFile(out,'w') as o:
  o.comment=z.comment
  for i in z.infolist():o.writestr(copy.copy(i),E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True) if i.filename=='word/document.xml' else E.tostring(f,encoding='UTF-8',xml_declaration=True,standalone=True) if i.filename=='word/footnotes.xml' else z.read(i.filename))
 print('scope 249, note IDs local',mapping,'sha',h(out.read_bytes()))
