import re,json,hashlib,copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as E
p=Path('w36-42-global');src=p/'w36-w37-law-necessity-pilot-NOT-RELEASE.docx';out=p/'w36-w37-law-necessity-rail-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();z=ZipFile(src);x=z.read('word/document.xml')
ids=['0AC5F7E6','67C3DA57','5F9C26C0','04878A37','5ECE1A20']
def para(id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',x,re.S);assert m,id;return m
m=para(ids[0]);s=x.rfind(b'<w:tbl>',0,m.start());end=para(ids[-1]).end();orig=x[s:end];assert re.findall(rb'w14:paraId="([^"]+)"',orig)==[i.encode() for i in ids]
for tag in [b'w:drawing',b'w:pict',b'm:oMath',b'w:bookmark',b'w:footnoteReference',b'w:hyperlink']:assert tag not in orig
q=orig.index(b'</w:tblGrid>')+len(b'</w:tblGrid>');row=orig[q:orig.index(b'</w:tr>',q)+7];rail,body=re.findall(rb'<w:tc>.*?</w:tc>',row,re.S);prefix=body[:body.index(b'<w:p ')]
head=orig[:q].replace(b'<w:tblGrid><w:gridCol w:w="240"/><w:gridCol w:w="10226"/></w:tblGrid>',b'<w:tblGrid><w:gridCol w:w="240"/><w:gridCol w:w="240"/><w:gridCol w:w="9986"/></w:tblGrid>')
def border(c,tag,active):
 return re.sub(rb'<w:'+tag.encode()+rb'\b[^>]*/>',lambda m:m.group() if active else b'<w:'+tag.encode()+b' w:val="nil"/>',c)
rows=[];depths=[1,1,2,2,0];opens=[True,False,True,True,False]
for id,depth,op in zip(ids,depths,opens):
 q=para(id).group();q=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',q)
 rc=[border(rail,'bottom',op and j==depth) for j in range(1,depth+1)]
 c=re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(10466-240*depth).encode()+m[2],prefix,count=1);c=re.sub(rb'<w:gridSpan\b[^>]*/>',b'',c)
 if depth<2:c=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+b'<w:gridSpan w:val="'+str(3-depth).encode()+b'"/>',c,count=1)
 rc.append(border(c,'bottom',op)+q+b'</w:tc>');rows.append(b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+b''.join(rc)+b'</w:tr>')
new=head+b''.join(rows)+b'</w:tbl>'
assert re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',orig,re.S)==re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',new,re.S)
assert re.findall(rb'w14:paraId="([^"]+)"',new)==[i.encode() for i in ids]
y=x[:s]+new+x[end:];assert y.replace(new,orig,1)==x
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';ns=re.search(rb'<w:document\b[^>]*>',x).group().replace(b'<w:document',b'<root')
tb=E.fromstring(ns+new+b'</root>')[0]
for row,dep,op in zip(tb.findall(W+'tr'),depths,opens):
 cs=row.findall(W+'tc');assert sum(int(c.find(W+'tcPr/'+W+'tcW').get(W+'w')) for c in cs)==10466
 right=[c.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for c in cs];bottom=[c.find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single' for c in cs];assert sum(right)==dep and all(right[:dep]) and not right[-1] and bottom[-1]==op
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(z.read(i)==w.read(i) for i in z.namelist() if i!='word/document.xml')
report={'source_sha':sha(src.read_bytes()),'pilot_sha':sha(out.read_bytes()),'scope':'W36 70–74','ids':ids,'depths':depths,'opens':opens,'width':10466,'inverse_xml_exact':True,'other_parts_exact':True,'removed_empty_rails_only':True,'visible_text_unchanged':True,'visual':'pending full Word','before':sha(orig),'after':sha(new)}
(p/'rail-section6-law-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report)
