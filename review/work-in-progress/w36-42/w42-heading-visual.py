from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import re,copy,hashlib,json
d=Path('w36-42-global');src=d/'w42-rails-pilot-NOT-RELEASE.docx';out=d/'w42-final-visual-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(src.read_bytes())=='da0743f68336ce853c96b1f4c7f7b7420b6748cb4c20e5da6258fcc4a316e626'
z=ZipFile(src);x=z.read('word/document.xml');y=x;patch=[]
le=json.loads((d/'w42-final-ledger.json').read_text());ids=[r['id'] for r in le if r['after'] and r['after'].startswith('اعتراض ')]
assert len(ids)==48,len(ids)
for id in ['615CAB8A','03D1E0BB',*ids]:
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',y,re.S);assert m
 a=m.group()
 if id in ['615CAB8A','03D1E0BB']:
  b=a.replace(b'<w:pPr>',b'<w:pPr><w:pageBreakBefore w:val="1"/>',1) if b'<w:pageBreakBefore' not in a else re.sub(rb'<w:pageBreakBefore[^>]*/>',b'<w:pageBreakBefore w:val="1"/>',a,count=1)
 else:
  b=a.replace(b'<w:pPr>',b'<w:pPr><w:keepNext w:val="1"/>',1) if b'<w:keepNext' not in a else re.sub(rb'<w:keepNext[^>]*/>',b'<w:keepNext w:val="1"/>',a,count=1)
 if a==b:continue
 yy=y[:m.start()]+b+y[m.end():];assert yy.replace(b,a,1)==y;y=yy
 patch.append({'anchor':id,'before':sha(a),'after':sha(b),'inverse':True})
ET.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(z.read(n)==w.read(n) for n in z.namelist() if n!='word/document.xml')
rep={'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'patch':patch,'reason':'Observed orphan section heading page15 and isolated objection titles at page ends. Explicit section start and keepNext on all 48 original objection headings, no text or new signal alteration.','strict_xml':True,'other_parts_exact':True}
(d/'w42-heading-visual-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(rep['candidate_sha'],len(patch))
pre=y[:y.index(b'<w:body>')+len(b'<w:body>')];sec=re.findall(rb'<w:sectPr(?:\s[^>]*?)?>.*?</w:sectPr>',y,re.S)[-1]
def pos(id):return re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>',y).start()
xml=pre+y[pos('39A8D480'):pos('260FE892')]+sec+b'</w:body></w:document>';ET.fromstring(xml)
with ZipFile(d/'w42-visual-final-excerpt.docx','w') as w:
 for inf in z.infolist():w.writestr(copy.copy(inf),xml if inf.filename=='word/document.xml' else z.read(inf.filename))
