from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from copy import copy,deepcopy
D=Path(__file__).resolve().parent
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
W='{'+N['w']+'}';A='{'+N['w14']+'}paraId'
with ZipFile(D/'DEF2-V2-NATIVE-PREVIEW.docx') as z:
 d=E.fromstring(z.read('word/document.xml'));b=d.find(W+'body');nodes=list(b);i=next(i for i,x in enumerate(nodes) if x.get(A)=='67A399D3');j=next(i for i,x in enumerate(nodes) if x.get(A)=='2047BA19'); scope=nodes[i:j+1];sect=deepcopy(b.find(W+'sectPr'))
 assert sum(len(x.xpath(".//w:p[@w14:paraId]",namespaces=N)) for x in scope)+sum(x.get(A) is not None for x in scope)>18
 for x in nodes:b.remove(x)
 for x in scope:b.append(x)
 b.append(sect)
 with ZipFile(D/'DEF2-V2-PROJECTION.docx','w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),E.tostring(d,encoding='UTF-8',xml_declaration=True,standalone=True) if inf.filename=='word/document.xml' else z.read(inf.filename))
 print(i,j,len(scope))
