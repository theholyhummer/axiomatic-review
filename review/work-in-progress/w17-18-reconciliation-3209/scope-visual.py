from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,copy,sys
p=Path(__file__).resolve().parent;d=json.loads((p/'reconciliation-native.json').read_text());ids=set((p/'native-body-anchors.txt').read_text().split())|{x['id'] for x in d['insertions']};W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';I=W+'id'
z=ZipFile(sys.argv[1]);root=E.fromstring(z.read('word/document.xml'));b=root.find(W+'body');fn=E.fromstring(z.read('word/footnotes.xml'))
for el in list(b):
 if el.tag==W+'sectPr':continue
 if not set(q.get(P) for q in el.iter(W+'p'))&ids:b.remove(el)
refs=set(q.get(I) for q in root.iter(W+'footnoteReference'))
for n in list(fn):
 if n.get(I) not in refs and n.get(I) not in ['-1','0']:fn.remove(n)
with ZipFile(sys.argv[2],'w') as out:
 for zi in z.infolist():
  data=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True) if zi.filename=='word/document.xml' else E.tostring(fn,encoding='UTF-8',xml_declaration=True,standalone=True) if zi.filename=='word/footnotes.xml' else z.read(zi.filename)
  out.writestr(copy.deepcopy(zi),data)
