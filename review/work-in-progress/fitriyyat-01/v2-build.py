import re,json,zipfile,copy,hashlib,html
from pathlib import Path
from xml.sax.saxutils import escape
D=Path('fitriyyat-01/v2');B=Path('recovery/r2-reviewed.docx')
rows=json.loads((D/'drafts.json').read_text())
def sh(x):return hashlib.sha256(x).hexdigest()
def pm(raw,a):
 m=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(m)==1,a;return m[0]
rp='<w:rPr><w:rFonts w:ascii="Lotus Light" w:hAnsi="Lotus Light" w:eastAsia="Lotus Light" w:cs="Lotus Light"/><w:sz w:val="28"/><w:szCs w:val="28"/><w:rtl w:val="1"/><w:lang w:val="ar-SA" w:bidi="ar-SA"/></w:rPr>'
def run(t):return f'<w:r>{rp}<w:t xml:space="preserve">{escape(t)}</w:t></w:r>'
def ref(fid):return f'<w:r><w:rPr><w:rStyle w:val="FootnoteReference"/><w:rtl w:val="1"/></w:rPr><w:footnoteReference w:id="{fid}"/></w:r>'
def pp(a,t,k,notes=None):
 st='Heading3' if k=='heading' else 'Normal'
 ppr=f'<w:pPr><w:pStyle w:val="{st}"/><w:bidi w:val="1"/><w:spacing w:before="0" w:after="0" w:line="280" w:lineRule="auto"/><w:jc w:val="center"/></w:pPr>'
 if k=='heading':ppr=ppr.replace('<w:bidi','<w:keepNext/><w:bidi',1)
 body=run(t)
 if notes: body=run(notes[0])+ref(81)+run(notes[1])+ref(82)+run(notes[2])
 return f'<w:p w14:paraId="{a}" w14:textId="77777777">{ppr}{body}</w:p>'
def cell(b,w,rail=False,start=False):
 br='<w:tcBorders><w:top w:val="nil"/><w:left w:val="nil"/><w:bottom w:val="'+('single' if start else 'nil')+'"'+(' w:sz="5" w:color="555555"' if start else '')+'/><w:right w:val="'+('single' if rail else 'nil')+'"'+(' w:sz="5" w:color="555555"' if rail else '')+'/></w:tcBorders>'
 return f'<w:tc><w:tcPr><w:tcW w:w="{w}" w:type="dxa"/>{br}</w:tcPr>{b}</w:tc>'
def table(steps):
 t='<w:tbl><w:tblPr><w:bidiVisual/><w:tblW w:w="10466" w:type="dxa"/><w:tblLayout w:type="fixed"/></w:tblPr><w:tblGrid><w:gridCol w:w="240"/><w:gridCol w:w="10226"/></w:tblGrid>'
 for i,r in enumerate(steps,1):
  body=pp(r['anchor'],r['second'],'step')
  if i in ([3,4] if len(steps)==5 else [4,5]):
   empty='<w:p><w:pPr><w:bidi/></w:pPr></w:p>'
   t+='<w:tr>'+cell(empty,240,True,True)+cell(body,10226,False,True)+'</w:tr>'
  else:
   b=cell(body,10466).replace('<w:tcBorders>','<w:gridSpan w:val="2"/><w:tcBorders>',1)
   t+='<w:tr>'+b+'</w:tr>'
 return t+'</w:tbl>'
notes=['ابن سينا، الإشارات والتنبيهات، النهج السادس، بيان أصناف الواجب قبولها، ص ٤١–٤٢ في النسخة المصورة بمكتبة NYU ACO، https://mc.dlib.nyu.edu/files/books/aub_aco001732/aub_aco001732_hi.pdf#page=91 .','محمد رضا المظفر، المنطق، باب مواد الأقيسة، قسم الفطريات، ص ٣٢١ بحسب عداد صفحات الملف المصور، https://al-basirah.net/wp-content/uploads/2024/10/%D9%83%D8%AA%D8%A7%D8%A8-%D9%85%D9%86%D8%B7%D9%82-%D8%A7%D9%84%D9%85%D8%B8%D9%81%D8%B1.pdf#page=321 .']
with zipfile.ZipFile(B) as z:
 raw=z.read('word/document.xml');f=z.read('word/footnotes.xml')
 assert max(map(int,re.findall(rb'<w:footnote\b[^>]*w:id="(-?\d+)"',f)))==80
 assert all(r['anchor'].encode() not in raw for r in rows)
 after=pm(raw,'76E00053');before=pm(raw,'0073B6D3');assert after.end()<=before.start()
 block='';steps=[]
 for i,r in enumerate(rows):
  if r['kind']=='step':steps.append(r);continue
  if steps:block+=table(steps);steps=[]
  if i==2:
   t=r['second'];s=t.index('والمظفر');e=t.index('وبهذا')
   block+=pp(r['anchor'],t,r['kind'],[t[:s],t[s:e],t[e:]])
  else:block+=pp(r['anchor'],r['second'],r['kind'])
 assert not steps
 block=block.encode()
 new=raw[:before.start()]+block+raw[before.start():]
 nf=''
 for i,n in enumerate(notes,81):
  nf+=f'<w:footnote w:id="{i}"><w:p><w:pPr><w:pStyle w:val="FootnoteText"/><w:bidi/><w:jc w:val="right"/></w:pPr><w:r><w:rPr><w:rStyle w:val="FootnoteReference"/></w:rPr><w:footnoteRef/></w:r>'+run(' '+n)+'</w:p></w:footnote>'
 nf=nf.encode();end=f.rfind(b'</w:footnotes>');fnew=f[:end]+nf+f[end:]
 assert new.replace(block,b'',1)==raw and fnew.replace(nf,b'',1)==f
 out=D/'native-pilot.docx'
 with zipfile.ZipFile(out,'w') as w:
  w.comment=z.comment
  for x in z.infolist():w.writestr(copy.copy(x),new if x.filename=='word/document.xml' else fnew if x.filename=='word/footnotes.xml' else z.read(x.filename))
 with zipfile.ZipFile(out) as w:assert all(w.read(x)==z.read(x) for x in z.namelist() if x not in ['word/document.xml','word/footnotes.xml'])
 from lxml import etree
 root=etree.fromstring(new);fr=etree.fromstring(fnew)
 ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
 for r in rows:
  p=root.xpath('//w:p[@w14:paraId="'+r['anchor']+'"]',namespaces=ns);assert len(p)==1
  assert ''.join(p[0].xpath('.//w:t/text()',namespaces=ns))==r['second'],r['anchor']
 report={'baseSHA':sh(B.read_bytes()),'candidateSHA':sh(out.read_bytes()),'baseXML':sh(raw),'candidateXML':sh(new),'baseFootnotes':sh(f),'candidateFootnotes':sh(fnew),'after':'76E00053','before':'0073B6D3','inserted':block.decode(),'insertedFootnotes':nf.decode(),'newAnchors':[r['anchor'] for r in rows],'footnoteIDs':[81,82],'inverseExact':True,'otherPartsExact':True,'fitch':{'tables':[{'rows':5,'branchStarts':[3,4],'join':5},{'rows':10,'branchStarts':[4,5],'join':6}],'branchDepth':1}}
 (D/'patch.json').write_text(json.dumps(report,ensure_ascii=False,separators=(',',':')))
 print({k:v for k,v in report.items() if k not in ['inserted','insertedFootnotes','newAnchors']})