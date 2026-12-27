from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
import hashlib,copy,re,json
D=Path('w23-25-recovery');src=D/'w25-native-fitch-candidate.docx';out=D/'w25-native-local-candidate.docx';w='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
h=lambda b:hashlib.sha256(b).hexdigest()
old='أرسطو، الطبيعيات، III.3، 202a13–202b29 (وحدة الفعل بحسب الواقع في المنفعل واختلاف معنيي الفعل والانفعال)؛ V.4، 227b–228a (وحدة الحركة النوعية والعددية)، ترجمة R. P. Hardie وR. K. Gaye.'
new=(D/'w25-note176-text.txt').read_text()
with ZipFile(src) as z:
 x=z.read('word/footnotes.xml')
 P=re.compile(rb'<w:footnote\b[^>]*w:id="176"[^>]*>.*?</w:footnote>',re.S)
 m=P.search(x);assert m and len(P.findall(x))==1
 n=m.group();assert old.encode() in n
 k=n.replace(old.encode(),escape(new).encode());assert k!=n
 y=x[:m.start()]+k+x[m.end():];assert y.replace(k,n,1)==x
 b=E.fromstring(y);notes=[v for v in b.iter(w+'footnote') if v.get(w+'id')=='176'];assert len(notes)==1 and ''.join(t.text or '' for t in notes[0].iter(w+'t'))==' '+new
 with ZipFile(out,'w') as o:
  for i in z.infolist():o.writestr(copy.copy(i),y if i.filename=='word/footnotes.xml' else z.read(i.filename))
 with ZipFile(out) as o:assert o.testzip() is None and all(z.read(f)==o.read(f) for f in z.namelist() if f!='word/footnotes.xml')
 (D/'w25-note176-report.json').write_text(json.dumps({'old':old,'new':new,'id':176,'candidate_sha256':h(out.read_bytes()),'base_sha256':h(src.read_bytes()),'inverse_note_bytes':True,'other_parts_exact':True,'primary_sources':['https://aristotle.johnhboyer.com/Phys/book/3/','https://aristotle.johnhboyer.com/Phys/book/5/']},ensure_ascii=False,indent=1))
 print(h(out.read_bytes()))
