from pathlib import Path
from zipfile import ZipFile
import re,json,hashlib,copy,html
from xml.sax.saxutils import escape
from lxml import etree as E
P=Path('w50-55-global');src=P/'w50-55-v2-rails-pilot-NOT-RELEASE.docx';out=P/'w56-w57-signal-native-NOT-RELEASE.docx';L=json.load(open(P/'combined-new-sections-ledger.json'));rows=L['entries']
sha=lambda b:hashlib.sha256(b).hexdigest()
with ZipFile(src) as z:x=z.read('word/document.xml');f=z.read('word/footnotes.xml')
oldids=set(re.findall(rb'w14:paraId="([^"]+)"',x+f));newids={r['id'].encode() for r in rows}|{q['paraId'].encode() for r in rows for q in r['footnotes']};assert len(newids)==len(rows)+8 and not oldids&newids
def para(data,a):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,a;return m
templates={'wasl':'1E5A92E4','title':'2A5C3490','prose':'6C4E0241','label':'53D26486','premise':'192EEC84','definition':'0F8D6CEB','section':'50F9207F','step':'4AAD0AAE','objection':'16D008A1','reply':'212702B4','signal':'09608797'}
tps={k:para(x,a).group() for k,a in templates.items()}
noteold=list(re.finditer(rb'<w:footnote\b[^>]*w:id="(-?\d+)"[^>]*>.*?</w:footnote>',f,re.S));assert max(int(m[1]) for m in noteold)==80
notetpl=next(m.group() for m in reversed(noteold) if len(re.findall(rb'<w:p\b',m.group()))==1 and b'<w:footnoteRef/>' in m.group())
refm=re.search(rb'<w:r>[^<]*<w:rPr>(?:(?!</w:rPr>).)*?</w:rPr><w:footnoteReference w:id="\d+"/></w:r>',x,re.S);assert refm
reftpl=refm.group()
note_run=re.findall(rb'<w:r>.*?</w:r>',notetpl,re.S);assert len(note_run)>=2
notepr=re.search(rb'<w:pPr>.*?</w:pPr>',notetpl,re.S).group();noteref=next(r for r in note_run if b'<w:footnoteRef/>' in r);ntstyle=re.search(rb'<w:rPr>.*?</w:rPr>',note_run[-1],re.S).group()
newnotes=[]
def run(style,t):
 return b'<w:r>'+style+b'<w:t xml:space="preserve">'+escape(t).encode()+b'</w:t></w:r>'
def mk(r):
 t=tps[r['kind']];pr=re.search(rb'<w:pPr>.*?</w:pPr>',t,re.S).group();pr=re.sub(rb'<w:sectPr\b[^>]*>.*?</w:sectPr>',b'',pr,flags=re.S)
 # preserve existing template style; branch tables remove inherited paragraph rails
 runs=re.findall(rb'<w:r(?:\s[^>]*)?>.*?</w:r>',t,re.S);m=next((re.search(rb'<w:rPr>.*?</w:rPr>',u,re.S) for u in runs if b'<w:t' in u and b'<w:rPr>' in u),None)
 assert m,r['kind'];style=m.group()
 out=b'<w:p w14:paraId="'+r['id'].encode()+b'" w14:textId="77777777">'+pr
 pos=0
 for q in r['footnotes']:
  off=q['offset'];assert pos<off<=len(r['text']);out+=run(style,r['text'][pos:off]);out+=re.sub(rb'w:id="\d+"',f'w:id="{q["id"]}"'.encode(),reftpl,count=1);pos=off
  note=b'<w:footnote w:id="'+str(q['id']).encode()+b'"><w:p w14:paraId="'+q['paraId'].encode()+b'">'+notepr+noteref+run(ntstyle,q['text'])+b'</w:p></w:footnote>'
  newnotes.append((q,note))
 if pos<len(r['text']):out+=run(style,r['text'][pos:])
 out+=b'</w:p>'
 return out
pmap={r['id']:mk(r) for r in rows}
# Reuse exact EthicsFitch table/cell style from the original chapter.
m=para(x,'4B0AB174');s=x.rfind(b'<w:tbl>',0,m.start());end=x.find(b'</w:tbl>',m.end())+8;tpl=x[s:end]
head=tpl[:tpl.index(b'<w:tblGrid>')];head=head.replace(b'EthicsFitch',b'EthicsFitchW56W57')
endgrid=tpl.index(b'</w:tblGrid>')+len(b'</w:tblGrid>');fr=tpl[endgrid:tpl.index(b'</w:tr>',endgrid)+7];cells=re.findall(rb'<w:tc>.*?</w:tc>',fr,re.S);assert len(cells)==2
rt,ct=cells;ct=ct[:ct.index(b'<w:p ')]
bottom=b'<w:bottom w:val="single" w:sz="5" w:color="555555" w:space="0"/>';nilb=b'<w:bottom w:val="nil"/>'
def width(c,w):return re.sub(rb'(<w:tcW w:w=")\d+(" w:type="dxa"/>)',lambda m:m[1]+str(w).encode()+m[2],c,count=1)
def build(group):
 maxd=max(d for _,d,_ in group);g=b'<w:tblGrid>'+b'<w:gridCol w:w="240"/>'*maxd+f'<w:gridCol w:w="{10466-240*maxd}"/>'.encode()+b'</w:tblGrid>';out=head+g
 for r,d,start in group:
  pp=re.sub(rb'<w:pBdr>.*?</w:pBdr>',b'',pmap[r['id']],flags=re.S)
  rails=b''.join(rt if start and j==d else rt.replace(bottom,nilb) for j in range(1,d+1))
  c=width(ct,10466-240*d);c=c if start else c.replace(bottom,nilb)
  span=maxd-d+1
  if span>1:c=re.sub(rb'(<w:tcW[^>]*/>)',lambda m:m.group()+f'<w:gridSpan w:val="{span}"/>'.encode(),c,count=1)
  out+=b'<w:tr><w:trPr><w:cantSplit/></w:trPr>'+rails+c+pp+b'</w:tc></w:tr>'
 return out+b'</w:tbl>'
# Explicit nested scopes. Root conclusions always outside the table.
steps={}
for r in rows:
 if r['kind']=='step':steps[(r['wasl'],int(r['text'].split()[0]))]=r
specs=[
 ('الوصل ٥٦',[(4,1,True)]),
 ('الوصل ٥٦',[(8,1,True),(9,1,False)]),
 ('الوصل ٥٦',[(14,1,True),(15,1,False),(16,2,True),(17,2,True)]),
 ('الوصل ٥٦',[(20,1,True),(21,1,False)]),
 ('الوصل ٥٧',[(2,1,True),(3,1,False),(4,2,True),(5,2,True),(6,3,True),(7,3,True)]),
 ('إشارة-1',[(4,1,True),(5,1,False),(6,1,False)]),
 ('إشارة-2',[(2,1,True)]),
 ('إشارة-2',[(4,1,True),(5,1,False),(6,1,False)]),
 ('إشارة-3',[(5,1,True),(6,1,True)]),
 ('إشارة-4',[(4,1,True),(5,1,False),(6,1,True)])
]
groups={};skip=set();fitch=[]
for w,sp in specs:
 group=[(steps[w,n],d,start) for n,d,start in sp];ids=[r['id'] for r,_,_ in group];groups[ids[0]]=build(group);skip.update(ids[1:]);fitch.append({'wasl':w,'ids':ids,'depth':[d for _,d,_ in group],'assumption':[start for _,_,start in group]})
block=b''.join(groups.get(r['id'],pmap[r['id']]) for r in rows if r['id'] not in skip)
left=para(x,L['after_original']);right=para(x,L['before_original']);assert left.end()==right.start()
y=x[:left.end()]+block+x[left.end():];assert y.replace(block,b'',1)==x
fnblock=b''.join(n for _,n in newnotes);assert len(newnotes)==8
fy=f.replace(b'</w:footnotes>',fnblock+b'</w:footnotes>',1);assert fy.replace(fnblock,b'',1)==f
with ZipFile(src) as z,ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else fy if i.filename=='word/footnotes.xml' else z.read(i.filename))
# Exact text and unique anchors, no shared edits.
def txt(b):return ''.join(html.unescape(t.decode()) for t in re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',b,re.S))
for r in rows:
 p=para(y,r['id']).group();assert txt(p)==r['text'] and sha(txt(p).encode())==r['sha256'],r['id']
for q,n in newnotes:assert txt(n)==q['text'] and sha(txt(n).encode())==q['sha256']
with ZipFile(src) as z,ZipFile(out) as w:assert w.testzip() is None and all(z.read(i)==w.read(i) for i in z.namelist() if i not in ('word/document.xml','word/footnotes.xml'))
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
with ZipFile(out) as z:
 for part in ['word/document.xml','word/footnotes.xml']:
  for _,v in E.iterparse(z.open(part),events=('end',),tag=W+'p'):v.clear()
report={'base_sha':sha(src.read_bytes()),'candidate_sha':sha(out.read_bytes()),'native_insertions':len(rows),'new_native_footnotes':len(newnotes),'fitch':fitch,'inverse_document_and_footnotes_xml_exact':True,'all_other_package_parts_exact':True,'visible_text_verified':True,'status':'isolated draft; Word visual inspection & model diagnostics pending; does not claim absolute soul denial'}
(P/'combined-new-sections-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));(P/'combined-new-sections-native-anchors.txt').write_text('\n'.join(r['id'] for r in rows)+'\n'+'\n'.join(q['paraId'] for q,_ in newnotes))
print(report['native_insertions'],report['new_native_footnotes'],report['candidate_sha'])
