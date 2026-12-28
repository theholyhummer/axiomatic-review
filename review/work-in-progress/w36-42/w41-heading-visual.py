from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import re,copy,hashlib,json
d=Path('w36-42-global');src=d/'w41-rails-pilot-NOT-RELEASE.docx';out=d/'w41-final-visual-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(src.read_bytes())=='7d10f07a0e06f9cf835e339592c946132fe6bb48bf46e17e137f22be29fe8ca4'
z=ZipFile(src);x=z.read('word/document.xml');y=x;patch=[]
for id in ['5B4819C0','16F82223','70352F96']:
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',y,re.S);assert m
 a=m.group();assert b"<w:pageBreakBefore" not in a
 b=a.replace(b"<w:pPr>",b'<w:pPr><w:pageBreakBefore w:val="1"/>',1)
 y2=y[:m.start()]+b+y[m.end():];assert y2.replace(b,a,1)==y;y=y2
 patch.append({'anchor':id,'before':sha(a),'after':sha(b),'inverse':True})
ET.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(z.read(n)==w.read(n) for n in z.namelist() if n!='word/document.xml')
rep={'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'patch':patch,'reason':'Observed orphaned section headings in visual pages 8,16,29; explicit page starts for W41 only. No text changed.','strict_xml':True,'other_parts_exact':True}
(d/'w41-heading-visual-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(rep['candidate_sha'])
# exact excerpt
pre=y[:y.index(b'<w:body>')+len(b'<w:body>')];sec=re.findall(rb'<w:sectPr(?:\s[^>]*?)?>.*?</w:sectPr>',y,re.S)[-1]
def pos(id):return re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>',y).start()
xml=pre+y[pos('1E87BDB4'):pos('39A8D480')]+sec+b'</w:body></w:document>';ET.fromstring(xml)
with ZipFile(d/'w41-visual-final-excerpt.docx','w') as w:
 for inf in z.infolist():w.writestr(copy.copy(inf),xml if inf.filename=='word/document.xml' else z.read(inf.filename))
