from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import re,json,hashlib,copy
d=Path('w36-42-global');src=d/'w42-signal-pilot-NOT-RELEASE.docx';out=d/'w42-rails-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(src.read_bytes())=='3701ef061b5abdb9976af003bf058f0146fbdedcebc1b63a0ec776bdb77de072'
z=ZipFile(src);x=z.read('word/document.xml');a=json.load(open(d/'w42-all-exact.json'));le=json.load(open(d/'w42-final-ledger.json'))
def para(data,id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,id;return m
def railblock(data,ids,depths,opens,caption):
 s=para(data,ids[0]).start();e=para(data,ids[-1]).end()
 lo=para(data,a[0]['id']).start();hi=para(data,'260FE892').start();st=[]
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
 if b'<w:tbl>' in orig:
  t0=orig.index(b'<w:tbl>');q=orig.index(b'</w:tblGrid>',t0)+len(b'</w:tblGrid>');template=orig[t0:q]
 else:
  p0=para(data,a[48]['id']).start();t0=data.rfind(b'<w:tbl>',0,p0);q=data.index(b'</w:tblGrid>',t0)+len(b'</w:tblGrid>');template=data[t0:q]
 bot=b'<w:bottom w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
 right=b'<w:right w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
 nil=b'<w:top w:val="nil"/><w:left w:val="nil"/><w:insideH w:val="nil"/><w:insideV w:val="nil"/>'
 rail=b'<w:tc><w:tcPr><w:tcW w:w="240" w:type="dxa"/><w:tcBorders>'+nil+bot+right+b'</w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="0" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr><w:p><w:pPr><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr></w:p></w:tc>'
 prefix=b'<w:tc><w:tcPr><w:tcW w:w="10226" w:type="dxa"/><w:tcBorders>'+nil+bot+b'<w:right w:val="nil"/></w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="90" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr>'
 depmax=max(depths);grid=b'<w:tblGrid>'+b'<w:gridCol w:w="240"/>'*depmax+b'<w:gridCol w:w="'+str(10466-240*depmax).encode()+b'"/></w:tblGrid>'
 head=re.sub(rb'<w:tblGrid>.*?</w:tblGrid>',grid,template,flags=re.S)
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
groups=[(48, 57, [1, 1, 2, 2, 1, 1, 2, 2, 1, 0], [1, 0, 1, 0, 0, 0, 1, 1, 0, 0], 'W42ExternalOrigin'), (60, 69, [1, 1, 2, 2, 3, 3, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 0, 0, 0, 0], 'W42Universality'), (72, 79, [1, 1, 2, 2, 2, 2, 1, 0], [1, 0, 1, 0, 0, 1, 0, 0], 'W42Acquisition'), (82, 92, [1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0], [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], 'W42Criterion'), (95, 103, [1, 1, 2, 2, 1, 1, 1, 1, 0], [1, 0, 1, 1, 0, 0, 0, 0, 0], 'W42Relation'), (106, 116, [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 'W42Noncircular'), (119, 129, [0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 0], [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0], 'W42MinimalOrigin'), (132, 141, [1, 1, 2, 2, 2, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 0, 0, 0, 0, 0], 'W42ApplicationGeneralization'), (144, 156, [0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0], 'W42ThreeRoles'), (159, 166, [1, 1, 1, 1, 1, 2, 2, 0], [1, 0, 0, 0, 0, 1, 1, 0], 'W42JudgmentDisclosure'), (169, 186, [1, 1, 2, 2, 1, 0, 1, 1, 2, 2, 1, 0, 1, 1, 2, 2, 1, 0], [1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0], 'W42ComparisonInfinityEmanation')]
y=x;reports=[]
for i,j,depths,opens,cap in groups:
 assert all(le[k]['status']=='local' for k in range(i,j+1)),cap
 assert len(depths)==len(opens)==j-i+1
 y,rep=railblock(y,[a[k]['id'] for k in range(i,j+1)],depths,opens,cap);reports.append(rep)
signal=json.loads((d/'w42-signal-native-ledger.json').read_text());step={}
trans=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
for q in signal:
 if q['kind']=='step':
  n=int(q['text'].split()[0].translate(trans));step[n]=q['id']
assert set(step)==set(range(1,31))
for i,j,depths,opens,c in [
 (1,7,[1,1,2,2,2,2,0],[1,0,1,0,1,0,0],'W42SignalUse'),
 (9,15,[1,1,2,1,1,1,0],[1,0,1,0,0,0,0],'W42SignalHabit'),
 (17,23,[1,1,2,1,1,1,0],[1,0,1,0,0,0,0],'W42SignalSuccess'),
 (25,29,[0,0,0,1,0],[0,0,0,1,0],'W42SignalEpistemic')]:
 y,rep=railblock(y,[step[k] for k in range(i,j+1)],depths,opens,c);reports.append(rep)
for i in [58,70,80,93,104,117,130,142,157,167,187,*range(189,197)]:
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
(d/'w42-rails-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report['candidate_sha'],len(reports))
