from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import json,copy,sys
p=Path(__file__).resolve().parent
r=json.loads((p/'native-report.json').read_text());ids={x['paraId'] for x in r['new_paragraphs']};n={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
z=ZipFile(sys.argv[1]);doc=E.fromstring(z.read('word/document.xml'));b=doc.find('w:body',n)
for el in list(b):
 if E.QName(el).localname=='sectPr':continue
 if el.get('{'+n['w14']+'}paraId') in ids:continue
 if set(el.xpath('.//@w14:paraId',namespaces=n))&ids:continue
 b.remove(el)
notes=E.fromstring(z.read('word/footnotes.xml'))
for el in list(notes):
 if int(el.get('{'+n['w']+'}id')) not in r['new_footnotes'].values() and int(el.get('{'+n['w']+'}id'))>0:notes.remove(el)
with ZipFile(sys.argv[2],'w') as out:
 for zi in z.infolist():
  data=E.tostring(doc,encoding='UTF-8',xml_declaration=True,standalone=True) if zi.filename=='word/document.xml' else E.tostring(notes,encoding='UTF-8',xml_declaration=True,standalone=True) if zi.filename=='word/footnotes.xml' else z.read(zi.filename)
  out.writestr(copy.deepcopy(zi),data)
