import re,json,hashlib,copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as E
P=Path('w36-42-global');src=P/'w36-batch08-pilot-NOT-RELEASE.docx';out=P/'w36-batch08-rail-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest()
with ZipFile(src) as z:x=z.read('word/document.xml')
a=json.load(open(P/'w36-all-exact.json'));ids=[r['id'] for r in a[46:64]]
def para(id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',x,re.S);assert m,id;return m
m=para(ids[0]);s=x.rfind(b'<w:tbl>',0,m.start());e=x.find(b'</w:tbl>',m.end())+8
t=x[s:e];q=t.index(b'</w:tblGrid>')+len(b'</w:tblGrid>')
first=t[q:t.index(b'</w:tr>',q)+7];rail_t,body_t=re.findall(rb'<w:tc>.*?</w:tc>',first,re.S)
prstart=body_t[:body_t.index(b'<w:p ')]
def border(v,direction,active):
 pat=rb'<w:'+direction.encode()+rb'\b[^>]*/>'
 return re.sub(pat,lambda m:m.group() if active else b'<w:'+direction.encode()+b' w:val="nil"/>',v)
def content(p,depth,start):
 c=re.sub(rb'(<w:tcW w=")\d+(" w:type="dxa"/>)',lambda m:m.group(),prstart) if False else prstart
 c=re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(10466-240*depth).encode()+m[2],c,count=1)
 c=re.sub(rb'<w:gridSpan\b[^>]*/>',b'',c)
 if depth<2:c=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+b'<w:gridSpan w:val="'+str(3-depth).encode()+b'"/>',c,count=1)
 return border(c,'bottom',start)+p+b'</w:tc>'
def rail(start):return border(rail_t,'bottom',start)
depths=[0,0,0,1,1,0,0,0,0,0,1,1,1]
opens=[False,False,False,True,False,False,False,False,False,False,True,True,True]
rows=[]
for id,dep,op in zip(ids[:13],depths,opens):
 b=para(id).group()
 rows.append(b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+b''.join(rail(op and j==dep) for j in range(1,dep+1))+content(b,dep,op)+b'</w:tr>')
new=t[:q]+b''.join(rows)+b'</w:tbl>'
assert re.findall(rb'w14:paraId="([^"]+)"',t)==re.findall(rb'w14:paraId="([^"]+)"',new)
# Step 14 is the branch result. Steps 17–18 are conclusions, while 7–9 and 15 are independent scientific HOLDs.
assert para(ids[13]).start()==e
end=para(ids[-1]).end();post=x[e:end];after=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',post)
oldblock=x[s:end];newblock=new+after
assert re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',oldblock,re.S)==re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',newblock,re.S)
y=x[:s]+newblock+x[end:];assert y.replace(newblock,oldblock,1)==x
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';ns=re.search(rb'<w:document\b[^>]*>',x).group().replace(b'<w:document',b'<root')
tbl=E.fromstring(ns+new+b'</root>')[0]
for row,dep,op in zip(tbl.findall(W+'tr'),depths,opens):
 c=row.findall(W+'tc');widths=[int(v.find(W+'tcPr/'+W+'tcW').get(W+'w')) for v in c]
 act=[v.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for v in c]
 bot=[v.find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single' for v in c]
 assert sum(widths)==10466 and sum(act)==dep and all(act[:dep]) and not act[-1]
 assert bot[-1]==op and (not dep or bot[dep-1]==op)
with ZipFile(src) as z,ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(src) as z,ZipFile(out) as w:assert w.testzip() is None and all(z.read(i)==w.read(i) for i in z.namelist() if i!='word/document.xml')
report={'source_sha':sha(src.read_bytes()),'pilot_sha':sha(out.read_bytes()),'scope':'W36 section 1 steps 1–18','anchors':ids,'depths':depths,'opens':opens,'conclusions_outside':['2ADD1BD1','6E12124A','6492155F'],'held_steps':['68CC0B6D','76DF3F71','6D91D300','7F80FC8F'],'inverse_exact':True,'other_parts_exact':True,'all_widths':10466,'visual':'not inspected in full Word','before_sha':sha(oldblock),'after_sha':sha(newblock)}
(P/'rail-section1-v2-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report)
