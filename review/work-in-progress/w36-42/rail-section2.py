import re,json,hashlib,copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as E
P=Path('w36-42-global');src=P/'w36-batch03-pilot-NOT-RELEASE.docx';out=P/'w36-batch03-rail-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest()
with ZipFile(src) as z:x=z.read('word/document.xml')
def paragraph(data,a):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,a;return m
bounds=['56BF4B9D','03C497DC','280293E3','05F03174','6AA5D547','76F3F016','074E8065','69A054AB','46DD03E1','27EAADD3']
m=paragraph(x,bounds[0]);s=x.rfind(b'<w:tbl>',0,m.start());e=x.find(b'</w:tbl>',m.end())+8
assert s>x.rfind(b'</w:tbl>',0,m.start())
t=x[s:e];g=t.index(b'<w:tblGrid>');q=t.index(b'</w:tblGrid>')+len(b'</w:tblGrid>')
first=t[q:t.index(b'</w:tr>',q)+7]
cells=re.findall(rb'<w:tc>.*?</w:tc>',first,re.S);assert len(cells)==2
rail_t,body_t=cells
pstart=body_t.index(b'<w:p ')
prstart=body_t[:pstart]
def bdr(v,direction,active):
 pat=rb'<w:'+direction.encode()+rb'\b[^>]*/>'
 return re.sub(pat,lambda m: m.group() if active else b'<w:'+direction.encode()+b' w:val="nil"/>',v)
def rail(start):return bdr(rail_t,'bottom',start)
def content(p,depth,start):
 c=re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(10466-240*depth).encode()+m[2],prstart,count=1)
 c=re.sub(rb'<w:gridSpan\b[^>]*/>',b'',c)
 if depth==1:
  c=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+b'<w:gridSpan w:val="2"/>',c,count=1)
 c=bdr(c,'bottom',start)
 return c+p+b'</w:tc>'
depths=[1,1,2,2,1,1,1,1,1,1];opens=[True,False,True,True,False,False,False,False,False,False]
rows=[]
for aid,depth,start in zip(bounds,depths,opens):
 p=paragraph(x,aid).group()
 rows.append(b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+b''.join(rail(start and j==depth) for j in range(1,depth+1))+content(p,depth,start)+b'</w:tr>')
new=t[:q]+b''.join(rows)+b'</w:tbl>'
assert re.findall(rb'w14:paraId="([^"]+)"',t)==re.findall(rb'w14:paraId="([^"]+)"',new)
# Scope discharges at 29 (outside the table); remove its residual right rail.
dis=paragraph(x,'79FA8938');assert dis.start()==e
old_dis=dis.group();new_dis=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',old_dis,count=1);assert old_dis!=new_dis
new_block=new+new_dis;old_block=x[s:dis.end()]
assert re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',old_block,re.S)==re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',new_block,re.S)
y=x[:s]+new_block+x[dis.end():];assert y.count(new_block)==1 and y.replace(new_block,old_block,1)==x
# Verify width, exact depth and the parent rail independent of border appearance.
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';ns=re.search(rb'<w:document\b[^>]*>',x).group().replace(b'<w:document',b'<root')
tbl=E.fromstring(ns+new+b'</root>')[0]
for row,dep,start in zip(tbl.findall(W+'tr'),depths,opens):
 c=row.findall(W+'tc');widths=[int(v.find(W+'tcPr/'+W+'tcW').get(W+'w')) for v in c]
 act=[v.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for v in c]
 assert sum(widths)==10466 and sum(act)==dep
 assert all(act[:dep]) and not act[-1]
 b=[v.find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single' for v in c]
 assert b[-1]==start and b[dep-1]==start and not any(b[:dep-1])
with ZipFile(src) as z,ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(src) as z,ZipFile(out) as w:assert w.testzip() is None and all(z.read(i)==w.read(i) for i in z.namelist() if i!='word/document.xml')
report={'source_sha':sha(src.read_bytes()),'pilot_sha':sha(out.read_bytes()),'scope':'W36 steps 19–29','anchors':bounds+['79FA8938'],'new_depths':depths,'open_assumptions':opens,'discharge_outside':'79FA8938','inverse_xml_byte_exact':True,'other_parts_exact':True,'all_widths':10466,'visual':'Not inspected in Word; NOT RELEASE','before_sha':sha(old_block),'after_sha':sha(new_block)}
(P/'rail-section2-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print(report)
