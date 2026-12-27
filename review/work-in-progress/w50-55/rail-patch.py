import re,json,hashlib,copy
from pathlib import Path
from zipfile import ZipFile
P=Path('w50-55-global');src=P/'w50-55-v2-pilot-NOT-RELEASE.docx';out=P/'w50-55-v2-rails-pilot-NOT-RELEASE.docx'
sha=lambda b:hashlib.sha256(b).hexdigest()
with ZipFile(src) as z:x=z.read('word/document.xml')
def paragraph(data,a):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,a;return m
def table_for(data,a):
 m=paragraph(data,a);s=data.rfind(b'<w:tbl>',0,m.start());e=data.find(b'</w:tbl>',m.end())+8
 assert s>data.rfind(b'</w:tbl>',0,m.start()) and e>m.end();return s,e,data[s:e]
s,e,t=table_for(x,'49365852')
head=t[:t.index(b'<w:tblGrid>')];endgrid=t.index(b'</w:tblGrid>')+len(b'</w:tblGrid>')
firstrow=t[endgrid:t.index(b'</w:tr>',endgrid)+7]
cells=re.findall(rb'<w:tc>.*?</w:tc>',firstrow,re.S);assert len(cells)==2
rail_t,cbody_t=cells
prstart=cbody_t[:cbody_t.index(b'<w:p ')]
single=b'<w:right w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
bottom=b'<w:bottom w:val="single" w:sz="5" w:color="555555" w:space="0"/>'
nilr=b'<w:right w:val="nil"/>'
nilb=b'<w:bottom w:val="nil"/>'
def cell_width(cell,width):
 return re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(width).encode()+m[2],cell,count=1)
def rail(active,start):
 v=rail_t
 if not active:v=v.replace(single,nilr)
 if not start:v=v.replace(bottom,nilb)
 return v
def content(p,width,span,start):
 assert len(p)==1 or isinstance(p,bytes)
 p=re.sub(rb'<w:pBdr>.*?</w:pBdr>',b'',p,flags=re.S)
 c=cell_width(prstart,width)
 if not start:c=c.replace(bottom,nilb)
 if span>1:
  c=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+f'<w:gridSpan w:val="{span}"/>'.encode(),c,count=1)
 return c+p+b'</w:tc>'
def build(data,rows,maxdepth):
 grid=b'<w:tblGrid>'+b'<w:gridCol w:w="240"/>'*maxdepth+f'<w:gridCol w:w="{10466-240*maxdepth}"/>'.encode()+b'</w:tblGrid>'
 body=[]
 for aid,depth,assumption in rows:
  assert 1<=depth<=maxdepth
  p=paragraph(data,aid).group()
  # primary parent rails stay active through nested assumption rows
  rc=b''.join(rail(True,assumption and j==depth) for j in range(1,depth+1))
  body.append(b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+rc+content(p,10466-240*depth,maxdepth-depth+1,assumption)+b'</w:tr>')
 return head+grid+b''.join(body)+b'</w:tbl>'
edits=[]
# W50 contradiction line inside its actual assumption scope, discharge remains next paragraph.
s,e,_=table_for(x,'49365852');e2=paragraph(x,'2DC363C5').end();assert x[e:paragraph(x,'2DC363C5').start()].strip()==b''
edits.append(('W50 proof 3-5',s,e2,build(x,[('49365852',1,True),('3C0FEDF5',1,False),('2DC363C5',1,False)],1)))
# W54 keep counterexample and falsification of entailment in assumption, then discharge at 7.
s,e,_=table_for(x,'4E33A42F');e2=paragraph(x,'180CD856').end()
edits.append(('W54 proof 3-6',s,e2,build(x,[('4E33A42F',1,True),('235753B1',1,False),('02EDF431',1,False),('180CD856',1,False)],1)))
# W53 one nested case tree, direct branch closes separately, mediator parent
# rail remains active under sensory/non-sensory sub-branches.
s=paragraph(x,'408F2DF0').start();_,e,_=table_for(x,'6927FAA8')
r=[('408F2DF0',1,True),('187561A4',1,True),('4781E0C3',1,False),
   ('63EBAF34',2,True),('6927FAA8',2,True),('05F4DF4A',2,False),
   ('57BFEFB1',3,True),('70C37CE7',3,True)]
edits.append(('W53 proof 2-9',s,e,build(x,r,3)))
edits.sort(key=lambda e:e[1]);assert all(a[2]<=b[1] for a,b in zip(edits,edits[1:]))
y=x
for _,s,e,v in reversed(edits):y=y[:s]+v+y[e:]
# exact inverse from recorded blocks (unique replacements)
rev=y;ledger=[]
for name,s,e,v in edits:
 old=x[s:e];assert rev.count(v)==1
 rev=rev.replace(v,old,1)
 ids_old=re.findall(rb'w14:paraId="([^"]+)"',old);ids_new=re.findall(rb'w14:paraId="([^"]+)"',v)
 assert ids_old==ids_new
 def texts(b):return re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',b,re.S)
 assert texts(old)==texts(v)
 ledger.append({'scope':name,'anchors':[a.decode() for a in ids_old],'before_sha':sha(old),'after_sha':sha(v),'before_xml':old.decode(),'after_xml':v.decode()})
assert rev==x
with ZipFile(src) as z,ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(src) as z,ZipFile(out) as w:assert w.testzip() is None and all(z.read(i)==w.read(i) for i in z.namelist() if i!='word/document.xml')
from lxml import etree as E
# Parse exact blocks with required inherited namespaces, and document stream.
with ZipFile(out) as z:
 for _,p in E.iterparse(z.open('word/document.xml'),events=('end',),tag='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}p'):p.clear()
(P/'rail-patch-ledger.json').write_text(json.dumps({'source_sha':sha(src.read_bytes()),'pilot_sha':sha(out.read_bytes()),'inverse_xml_byte_exact':True,'all_other_parts_exact':True,'text_and_anchor_sequence_exact':True,'status':'Fitch XML structure repaired; neither Word nor PDF visual geometry available here, NOT RELEASE','rows':ledger},ensure_ascii=False,indent=2))
print('rails patched',len(edits),sha(out.read_bytes()))
