from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
import hashlib,copy,re,json
D=Path('w23-25-recovery');src=D/'w24-native-fitch-candidate.docx';out=D/'w24-native-local-candidate.docx';w='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
h=lambda b:hashlib.sha256(b).hexdigest()
old='المجموع مأخوذ من جهة اجتماع المقومات. وقد تنتفي كفاية كل واحد على انفراده مع ثبوت الكفاية عند اجتماعهما. فمن جهة التوقف العلي يطلب في رد المجموع حكم على هذا الاجتماع أو على امتناع الجهة المساهمة لأحد الطرفين، فوق رد استقلال كل واحد.'
new='في اجتماع مقتضيين قد يتوقف حصول الأثر على اجتماعهما مع امتناع حصوله من كل واحد منفردا. ويتناول سلب الاقتضاء المنفرد نسبة الأثر إلى أحدهما من جهة استقلاله؛ ومن جهة الاجتماع يتناول الحكم النسبة إلى مجموع ما أخذ في تمام القوام.'
with ZipFile(src) as z:
 x=z.read('word/footnotes.xml')
 P=re.compile(rb'<w:footnote\b[^>]*w:id="175"[^>]*>.*?</w:footnote>',re.S)
 m=P.search(x);assert m and len(P.findall(x))==1
 n=m.group();assert old.encode() in n
 k=n.replace(old.encode(),escape(new).encode());assert k!=n
 y=x[:m.start()]+k+x[m.end():];assert y.replace(k,n,1)==x
 b=E.fromstring(y);notes=[v for v in b.iter(w+'footnote') if v.get(w+'id')=='175'];assert len(notes)==1 and ''.join(t.text or '' for t in notes[0].iter(w+'t'))==' '+new
 with ZipFile(out,'w') as o:
  for i in z.infolist():o.writestr(copy.copy(i),y if i.filename=='word/footnotes.xml' else z.read(i.filename))
 with ZipFile(out) as o:assert o.testzip() is None and all(z.read(f)==o.read(f) for f in z.namelist() if f!='word/footnotes.xml')
 (D/'w24-note175-report.json').write_text(json.dumps({'old':old,'new':new,'id':175,'candidate_sha256':h(out.read_bytes()),'base_sha256':h(src.read_bytes()),'inverse_note_bytes':True,'other_parts_exact':True},ensure_ascii=False,indent=1))
 (D/'w24-note175-model-input.json').write_text(json.dumps([{'anchor':'note175','version':'joint-repaired-note','text':new}],ensure_ascii=False))
 print(h(out.read_bytes()))
