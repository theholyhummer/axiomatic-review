from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
from xml.sax.saxutils import escape
import re,hashlib,copy,json,html
d=Path('w36-42-global');src=d/'w42-pilot-NOT-RELEASE.docx';out=d/'w42-signal-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())=='ee46da52c0c6fa7082d5e99f00a62e9749ce2277b9f3c7b553bba50f38332777'
z=ZipFile(src);x=z.read('word/document.xml')
def para(id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',x,re.S);assert m,id;return m
ids=set(i.decode() for i in re.findall(rb'w14:paraId="([A-F0-9]{8})"',x));rows=[];pp=[]
templates={'heading':'6C61DECE','premise':'524D873A','definition':'78BF5600','step':'01AD765B','objection':'7AE4982C'}
for i,line in enumerate((d/'w42-criterion-signal-insertion-v2.txt').read_text().splitlines()):
 s=line.strip()
 if not s or s.startswith('End signal'):continue
 s=s.replace('ما predicted من الظاهرة','ما توقعه القانون من الظاهرة')
 if s.startswith('§ '):kind='heading';s=s[2:];s='ملحق الاعتراضات:' if s=='ملحق الاعتراضات' else s+':'
 elif s.startswith('القسم '):kind='heading'
 elif re.match(r'^م[٠-٩]+:',s):kind='premise'
 elif re.match(r'^ت[٠-٩]+(?:\*|:)',s):kind='definition'
 elif re.match(r'^[٠-٩]+ ',s):kind='step'
 elif s.startswith(('اعتراض ','رد الجواب:')):kind='objection'
 else:raise ValueError(s[:70])
 newid=f'E42{len(rows)+1:05X}';assert newid not in ids;ids.add(newid)
 old=para(templates[kind]).group()
 old=re.sub(rb'w14:paraId="[A-F0-9]{8}"',b'w14:paraId="'+newid.encode()+b'"',old,count=1)
 old=re.sub(rb'w14:textId="[A-F0-9]{8}"',b'w14:textId="'+newid.encode()+b'"',old,count=1)
 ppr=re.search(rb'<w:pPr>.*?</w:pPr>',old,re.S);assert ppr
 pr=re.sub(rb'<w:pBdr>.*?</w:pBdr>',b'',ppr.group(),flags=re.S)
 pr=re.sub(rb'<w:pageBreakBefore(?:\s[^>]*)?/>',b'',pr)
 start=old[:old.index(b'<w:pPr>')]
 rr=re.search(rb'<w:r(?:\s[^>]*)?>.*?</w:r>',old,re.S);assert rr
 rpr=re.search(rb'<w:rPr>.*?</w:rPr>',rr.group(),re.S)
 rpr=rpr.group() if rpr else b''
 # Use one uniform native text run while preserving inherited font/BiDi formatting; appendices preserve separate title run.
 r=b'<w:r>'+rpr+b'<w:t xml:space="preserve">'+escape(s).encode()+b'</w:t></w:r>'
 q=start+pr+r+b'</w:p>'
 assert not re.search(rb'w:(?:drawing|pict|footnoteReference|hyperlink)|m:oMath',q)
 assert not re.search(r'فحسب|دليل مستقل|دليل زائد|predicted|[٠-٩][–-][٠-٩]',s)
 rows.append({'id':newid,'kind':kind,'text':s,'sha256':sha(s.encode()),'v2_line':i})
 pp.append(q)
pos=para('3EAA1F95').end();nextpos=para('260FE892').start()
assert pos<=nextpos and not re.search(rb'<w:t[^>]*>[^<]+</w:t>',x[pos:nextpos]),x[pos:nextpos][:200]
new=b''.join(pp);y=x[:pos]+new+x[pos:];assert y[:pos]+y[pos+len(new):]==x
ET.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for j in z.infolist():w.writestr(copy.copy(j),y if j.filename=='word/document.xml' else z.read(j.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
(d/'w42-signal-native-ledger.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2))
(d/'w42-signal-native-report.json').write_text(json.dumps({'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'insert_after':'3EAA1F95','before_next':'260FE892','new_paragraphs':len(rows),'insert_sha':sha(new),'inverse_byte_exact':True,'strict_xml':True,'other_parts_exact':True},ensure_ascii=False,indent=2))
print(len(rows),sha(out.read_bytes()))
