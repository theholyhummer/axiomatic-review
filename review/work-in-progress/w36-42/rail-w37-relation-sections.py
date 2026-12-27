import re,json,hashlib,copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as E
p=Path('w36-42-global');src=p/'w37-relation-root-w36-rails-pilot-NOT-RELEASE.docx';out=p/'w37-relation-root-all-rails-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();z=ZipFile(src);x=z.read('word/document.xml');a=json.load(open(p/'w37-all-exact.json'))
def para(data,id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,id;return m
def railblock(data,ids,depths,opens,caption):
 m=para(data,ids[0]);tbstart=data.rfind(b'<w:tbl>',0,m.start());s=tbstart if tbstart>data.rfind(b'</w:tbl>',0,m.start()) else m.start();last=para(data,ids[-1]);end=last.end();e0=data.find(b'</w:tbl>',last.end())
 # if final conclusion in table, include closing if no anchored rows follow
 s2=data.rfind(b'<w:tbl>',0,last.start())
 if s2>data.rfind(b'</w:tbl>',0,last.start()):
  end=e0+8
 orig=data[s:end];assert re.findall(rb'w14:paraId="([^"]+)"',orig)==[i.encode() for i in ids],(caption,re.findall(rb'w14:paraId="([^"]+)"',orig))
 for tag in [b'w:drawing',b'w:pict',b'm:oMath',b'w:bookmark',b'w:footnoteReference',b'w:hyperlink']:assert tag not in orig,(caption,tag)
 t0=orig.index(b'<w:tbl>');q=orig.index(b'</w:tblGrid>',t0)+len(b'</w:tblGrid>')
 bot=b'<w:bottom w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
 right=b'<w:right w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
 nil=b'<w:top w:val="nil"/><w:left w:val="nil"/><w:insideH w:val="nil"/><w:insideV w:val="nil"/>'
 rail=b'<w:tc><w:tcPr><w:tcW w:w="240" w:type="dxa"/><w:tcBorders>'+nil+bot+right+b'</w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="0" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr><w:p><w:pPr><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr></w:p></w:tc>'
 prefix=b'<w:tc><w:tcPr><w:tcW w:w="10226" w:type="dxa"/><w:tcBorders>'+nil+bot+b'<w:right w:val="nil"/></w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="90" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr>'
 depmax=max(depths)
 grid=b'<w:tblGrid>'+b'<w:gridCol w:w="240"/>'*depmax+b'<w:gridCol w:w="'+str(10466-240*depmax).encode()+b'"/></w:tblGrid>'
 head=re.sub(rb'<w:tblGrid>.*?</w:tblGrid>',grid,orig[t0:q],flags=re.S);head=re.sub(rb'<w:tblCaption w:val="[^"]+"/>',b'<w:tblCaption w:val="'+caption.encode()+b'"/>',head,count=1)
 def border(c,tag,active):
  return re.sub(rb'<w:'+tag.encode()+rb'\b[^>]*/>',lambda m:m.group() if active else b'<w:'+tag.encode()+b' w:val="nil"/>',c)
 rows=[]
 for id,dep,op in zip(ids,depths,opens):
  b=para(data,id).group();b=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',b)
  r=[border(rail,'bottom',op and j==dep) for j in range(1,dep+1)]
  c=re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(10466-240*dep).encode()+m[2],prefix,count=1);c=re.sub(rb'<w:gridSpan\b[^>]*/>',b'',c)
  if dep<depmax:c=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+b'<w:gridSpan w:val="'+str(depmax+1-dep).encode()+b'"/>',c,count=1)
  r.append(border(c,'bottom',op)+b+b'</w:tc>');rows.append(b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+b''.join(r)+b'</w:tr>')
 new=head+b''.join(rows)+b'</w:tbl>'
 assert re.findall(rb'<w:t(?:\s[^>]*?(?<!/))?>([^<]*)</w:t>',orig,re.S)==re.findall(rb'<w:t(?:\s[^>]*?(?<!/))?>([^<]*)</w:t>',new,re.S)
 W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';ns=re.search(rb'<w:document\b[^>]*>',data).group().replace(b'<w:document',b'<root')
 tb=E.fromstring(ns+new+b'</root>')[0]
 for row,dep,op in zip(tb.findall(W+'tr'),depths,opens):
  cs=row.findall(W+'tc');assert sum(int(c.find(W+'tcPr/'+W+'tcW').get(W+'w')) for c in cs)==10466
  right=[c.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for c in cs];bottom=[c.find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single' for c in cs]
  assert sum(right)==dep and all(right[:dep]) and not right[-1] and bottom[-1]==op
 yy=data[:s]+new+data[end:];assert yy.replace(new,orig,1)==data
 return yy,{'scope':caption,'anchors':ids,'depths':depths,'opens':opens,'before_sha':sha(orig),'after_sha':sha(new),'inverse':True,'visible_text_exact':True,'width':10466}
groups=[
 (39,45,[1,1,1,2,2,0,0],[True,False,False,True,True,False,False],'W37Distinction'),
 (46,53,[1,1,2,2,3,3,0,0],[True,False,True,True,True,True,False,False],'W37ExternalDifference'),
 (55,69,[1,1,1,1,1,0,0,1,1,1,1,2,2,0,0],[True,False,False,False,False,False,False,True,False,False,False,True,True,False,False],'W37Relata'),
 (70,79,[1,1,2,2,2,2,3,3,0,0],[True,False,True,False,False,True,True,True,False,False],'W37ReceptiveSpecificity'),
 (80,90,[1,1,2,2,3,3,3,2,3,0,0],[True,False,True,True,True,True,True,False,True,False,False],'W37ThirdEntity'),
 (96,102,[1,1,2,2,0,0,0],[True,False,True,True,False,False,False],'W37Determination')]
y=x;reports=[]
for i,j,d,o,c in groups:
 print(c,flush=True);y,r=railblock(y,[v['id'] for v in a[i:j+1]],d,o,c);reports.append(r)
# ordinary givens and final recap: no open assumption line
for i in [92,93,94,95]:
 id=a[i]['id'];m=para(y,id);old=m.group();new=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',old)
 if old!=new:
  y2=y[:m.start()]+new+y[m.end():];assert y2.replace(new,old,1)==y
  y=y2;reports.append({'scope':'ordinary unrailed paragraph','anchor':id,'before_sha':sha(old),'after_sha':sha(new),'inverse':True})
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(z.read(i)==w.read(i) for i in z.namelist() if i!='word/document.xml')
report={'base_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'other_parts_exact':True,'reports':reports,'visual':'pending full Word'}
(p/'rail-w37-relation-sections-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report['candidate_sha'],len(reports))
