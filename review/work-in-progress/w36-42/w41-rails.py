from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import re,json,hashlib,copy
d=Path('w36-42-global');src=d/'w41-pilot-NOT-RELEASE.docx';out=d/'w41-rails-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(src.read_bytes())=='502e1b6a7675721a5b1cd6e1ea434d7805c81dbae40473b63f50490e2cad53d6'
z=ZipFile(src);x=z.read('word/document.xml');a=json.load(open(d/'w41-all-exact.json'));le=json.load(open(d/'w41-final-ledger.json'))
def para(data,id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,id;return m
def railblock(data,ids,depths,opens,caption):
 s=para(data,ids[0]).start();e=para(data,ids[-1]).end()
 lo=para(data,a[0]['id']).start();hi=para(data,'39A8D480').start();st=[]
 for t in re.finditer(rb'<w:tbl(?:\s[^>]*?)?>|</w:tbl>',data[lo:hi]):
  if t.group().startswith(b'</'):
   i=st.pop()
   if not st:
    j=lo+t.end()
    if i<s<j:s=i
    if i<e<j:e=j
  else:st.append(lo+t.start())
 assert not st
 orig=data[s:e];assert re.findall(rb'w14:paraId="([^"]+)"',orig)==[i.encode() for i in ids],caption
 for tag in [b'w:drawing',b'w:pict',b'm:oMath',b'w:bookmark',b'w:footnoteReference',b'w:hyperlink']:assert tag not in orig,(caption,tag)
 t0=orig.index(b'<w:tbl>');q=orig.index(b'</w:tblGrid>',t0)+len(b'</w:tblGrid>')
 bot=b'<w:bottom w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
 right=b'<w:right w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
 nil=b'<w:top w:val="nil"/><w:left w:val="nil"/><w:insideH w:val="nil"/><w:insideV w:val="nil"/>'
 rail=b'<w:tc><w:tcPr><w:tcW w:w="240" w:type="dxa"/><w:tcBorders>'+nil+bot+right+b'</w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="0" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr><w:p><w:pPr><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr></w:p></w:tc>'
 prefix=b'<w:tc><w:tcPr><w:tcW w:w="10226" w:type="dxa"/><w:tcBorders>'+nil+bot+b'<w:right w:val="nil"/></w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="90" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr>'
 depmax=max(depths);grid=b'<w:tblGrid>'+b'<w:gridCol w:w="240"/>'*depmax+b'<w:gridCol w:w="'+str(10466-240*depmax).encode()+b'"/></w:tblGrid>'
 head=re.sub(rb'<w:tblGrid>.*?</w:tblGrid>',grid,orig[t0:q],flags=re.S)
 head=re.sub(rb'<w:tblCaption w:val="[^"]+"/>',b'<w:tblCaption w:val="'+caption.encode()+b'"/>',head,count=1)
 def border(c,tag,active):
  return re.sub(rb'<w:'+tag.encode()+rb'\b[^>]*/>',lambda m:m.group() if active else b'<w:'+tag.encode()+b' w:val="nil"/>',c)
 rows=[]
 for id,dep,op in zip(ids,depths,opens):
  b=para(data,id).group();b=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',b)
  r=[border(rail,'bottom',op and j==dep) for j in range(1,dep+1)]
  c=re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(10466-240*dep).encode()+m[2],prefix,count=1)
  if dep<depmax:c=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+b'<w:gridSpan w:val="'+str(depmax+1-dep).encode()+b'"/>',c,count=1)
  r.append(border(c,'bottom',op)+b+b'</w:tc>');rows.append(b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+b''.join(r)+b'</w:tr>')
 new=head+b''.join(rows)+b'</w:tbl>'
 assert re.findall(rb'<w:t(?:\s[^>]*?(?<!/))?>([^<]*)</w:t>',orig,re.S)==re.findall(rb'<w:t(?:\s[^>]*?(?<!/))?>([^<]*)</w:t>',new,re.S)
 W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';ns=re.search(rb'<w:document\b[^>]*>',data).group().replace(b'<w:document',b'<root')
 tb=ET.fromstring(ns+new+b'</root>')[0]
 for row,dep,op in zip(tb.findall(W+'tr'),depths,opens):
  cs=row.findall(W+'tc');assert sum(int(c.find(W+'tcPr/'+W+'tcW').get(W+'w')) for c in cs)==10466
  r=[c.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for c in cs]
  b=[c.find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single' for c in cs]
  assert sum(r)==dep and all(r[:dep]) and not r[-1] and b[-1]==op
 yy=data[:s]+new+data[e:];assert yy.replace(new,orig,1)==data
 return yy,{'scope':caption,'anchors':ids,'depths':depths,'opens':opens,'before_sha':sha(orig),'after_sha':sha(new),'inverse':True,'visible_text_exact':True,'width':10466}
groups=[(45, 57, [1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 0], [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], 'W41Analysis'), (60, 65, [1, 1, 2, 2, 1, 0], [1, 0, 1, 1, 0, 0], 'W41RuleRank'), (68, 74, [1, 1, 2, 2, 1, 1, 0], [1, 0, 1, 1, 0, 0, 0], 'W41Representation'), (77, 87, [1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0], [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0], 'W41Math'), (90, 98, [1, 1, 2, 1, 1, 2, 2, 1, 0], [1, 0, 1, 0, 0, 1, 1, 0, 0], 'W41Intuition'), (101, 108, [1, 1, 2, 2, 2, 1, 1, 0], [1, 0, 1, 0, 1, 0, 0, 0], 'W41Necessity'), (111, 119, [1, 1, 2, 1, 1, 2, 2, 1, 0], [1, 0, 1, 0, 0, 1, 1, 0, 0], 'W41Logicism'), (122, 131, [1, 1, 2, 2, 1, 1, 2, 2, 1, 0], [1, 0, 1, 0, 0, 0, 1, 1, 0, 0], 'W41Nominalism'), (134, 143, [1, 1, 2, 2, 1, 1, 2, 1, 1, 0], [1, 0, 1, 0, 0, 0, 1, 0, 0, 0], 'W41Empirical'), (146, 152, [1, 1, 1, 2, 2, 1, 0], [1, 0, 0, 1, 1, 0, 0], 'W41Synthesis')]
y=x;reports=[]
for i,j,depths,opens,cap in groups:
 assert all(le[k]['status']=='local' for k in range(i,j+1)),cap
 assert len(depths)==len(opens)==j-i+1
 y,rep=railblock(y,[a[k]['id'] for k in range(i,j+1)],depths,opens,cap);reports.append(rep)
for i in [58,66,75,88,99,109,120,132,144,153,*range(155,165)]:
 if le[i]['status']!='local':continue
 m=para(y,a[i]['id']);old=m.group();new=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',old)
 if old!=new:
  y2=y[:m.start()]+new+y[m.end():];assert y2.replace(new,old,1)==y;y=y2
  reports.append({'scope':'ordinary unrailed result','anchor':a[i]['id'],'before_sha':sha(old),'after_sha':sha(new),'inverse':True})
ET.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':ET.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(z.read(n)==w.read(n) for n in z.namelist() if n!='word/document.xml')
report={'source_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'reports':reports,'held_outer_tables_preserved':[],'strict_xml':True,'other_parts_exact':True,'visual':'pending','status':'NOT RELEASE'}
(d/'w41-rails-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report['candidate_sha'],len(reports))
