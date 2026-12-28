from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import copy,json,hashlib
D=Path(__file__).parent;src=D/'w47-native-final-candidate.docx';out=D/'w47-visual-final.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';h=lambda b:hashlib.sha256(b).hexdigest()
with ZipFile(src)as z:
 r=E.fromstring(z.read('word/document.xml'));fn=E.fromstring(z.read('word/footnotes.xml'));b=r.find(W+'body');start=next(n for n in b if any(p.get(A)=='1AA74573'for p in n.iter(W+'p')));end=next(n for n in b if any(p.get(A)=='69119889'for p in n.iter(W+'p')));keep=list(b)[b.index(start):b.index(end)];sec=b.find(W+'sectPr')
 for n in list(b):
  if n not in keep and n is not sec:b.remove(n)
 refs=list(r.iter(W+'footnoteReference'));m={str(i):str(i-4700)for i in range(4701,4706)};assert [n.get(W+'id')for n in refs]==list(m)
 for n in refs:n.set(W+'id',m[n.get(W+'id')])
 for n in list(fn):
  id=n.get(W+'id')
  if id in m:n.set(W+'id',m[id])
  elif id not in ('-1','0'):fn.remove(n)
 assert len([p for p in b.iter(W+'p')if p.get(A)and ''.join(t.text or ''for t in p.iter(W+'t')).strip()])==126
 with ZipFile(out,'w')as o:
  o.comment=z.comment
  for i in z.infolist():o.writestr(copy.copy(i),E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)if i.filename=='word/document.xml'else E.tostring(fn,encoding='UTF-8',xml_declaration=True,standalone=True)if i.filename=='word/footnotes.xml'else z.read(i.filename))
 print('visual scope126 notes',m,'sha',h(out.read_bytes()))
