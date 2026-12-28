from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import re,copy,hashlib,json
d=Path('w36-42-global');src=d/'w39-rails-pilot-NOT-RELEASE.docx';out=d/'w39-final-visual-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(src.read_bytes())=='1f866aeb58c9382589cd7105f75979bc8485185b1e7112ba062a88661a4973d0'
z=ZipFile(src);x=z.read('word/document.xml');y=x;patch=[]
for id in ['7DE5C802','6D6CAD3E']:
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',y,re.S);assert m
 a=m.group();assert a.count(b'<w:pageBreakBefore w:val="0"/>')==1
 b=a.replace(b'<w:pageBreakBefore w:val="0"/>',b'<w:pageBreakBefore w:val="1"/>',1)
 y2=y[:m.start()]+b+y[m.end():];assert y2.replace(b,a,1)==y;y=y2
 patch.append({'anchor':id,'before':sha(a),'after':sha(b),'inverse':True})
# Ordinary signal has enumerated explanatory paragraphs, not assumption subproofs.
for id in ['1B3947A9','7F7EE233','41B8CD7E','69B02420','2566D929','75A5C532','738AFE0E']:
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',y,re.S);assert m
 a=m.group();b=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',a);assert a!=b
 y2=y[:m.start()]+b+y[m.end():];assert y2.replace(b,a,1)==y;y=y2
 patch.append({'anchor':id,'before':sha(a),'after':sha(b),'inverse':True,'role':'ordinary explanatory list, no proof assumption rails'})
ET.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(z.read(n)==w.read(n) for n in z.namelist() if n!='word/document.xml')
rep={'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'patch':patch,'reason':'Observed orphaned signal title and heading due native one-row table; keep heading with following prose by page start within W39 only. Remove seven stray rails in the ordinary explanatory list; no text changed.','strict_xml':True,'other_parts_exact':True}
(d/'w39-heading-visual-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(rep['candidate_sha'])
# exact excerpt
pre=y[:y.index(b'<w:body>')+len(b'<w:body>')];sec=re.findall(rb'<w:sectPr(?:\s[^>]*?)?>.*?</w:sectPr>',y,re.S)[-1]
def pos(id):return re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>',y).start()
xml=pre+y[pos('1AEC9942'):pos('6F27938F')]+sec+b'</w:body></w:document>';ET.fromstring(xml)
with ZipFile(d/'w39-visual-final-excerpt.docx','w') as w:
 for inf in z.infolist():w.writestr(copy.copy(inf),xml if inf.filename=='word/document.xml' else z.read(inf.filename))
