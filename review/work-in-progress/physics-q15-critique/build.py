import json,re,zipfile,hashlib,html,copy
from pathlib import Path
from lxml import etree as E
d=Path(__file__).parent
base=Path(__import__('sys').argv[1])
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(base.read_bytes())=='362fd8f5ca1957d61006238e600da2bc8b5a60dba357c3ee1f1aa53713aea69a', 'Expected exact META v7 candidate'
z=zipfile.ZipFile(base);doc=z.read('word/document.xml');foot=z.read('word/footnotes.xml')
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
def get(a):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',doc,re.S)
 assert m,a
 return m
a=get('0AA2A104');b=get('4313AB85');assert a.end()<b.start();assert re.fullmatch(rb'\s*(?:</w:sdtContent>\s*</w:sdt>\s*)?',doc[a.end():b.start()]),doc[a.end():b.start()]
used=set(re.findall(rb'w14:paraId="([A-Fa-f0-9]{8})"',doc+foot))
pids=[]
def alloc(key):
 x=sha(key.encode())[:8].upper()
 assert x.encode() not in used,x
 used.add(x.encode());pids.append(x)
 return x
def part(raw,tag):
 m=re.search(fr'<w:{tag}\b[^>]*>.*?</w:{tag}>'.encode(),raw,re.S);assert m,tag;return m.group().decode()
H=get('7A0200B0').group();P=get('7A0200B1').group();S=get('14EAAFF2').group()
hp,hr=part(H,'pPr'),part(H,'rPr');pp,pr=part(P,'pPr'),part(P,'rPr')
step_p=part(S,'pPr');step_r=re.search(rb'<w:r(?:\s[^>]*)?>.*?</w:r>',S,re.S).group();sr=part(step_r,'rPr')
fp=part(re.search(rb'<w:footnote w:id="1">.*?</w:footnote>',foot,re.S).group(),'pPr')
ft=re.search(rb'<w:footnote w:id="1">.*?</w:footnote>',foot,re.S).group()
reference=re.search(rb'<w:r><w:rPr>.*?</w:rPr><w:footnoteRef/></w:r>',ft,re.S).group().decode()
fr=part(re.findall(rb'<w:r>.*?</w:r>',ft,re.S)[1],'rPr')
rows=[]
for line in (d/'second-draft.txt').read_text().splitlines():
 typ,txt=line.split('|',1);m=re.search(r' \[(N\d+)\]$',txt); note=m.group(1) if m else None
 rows.append([typ,txt[:m.start()] if m else txt,note])
nt=json.loads((d/'source-notes.json').read_text()); note_info={i:{'second':nt[x[2]],'anchor':sha(f'PHYS-Q15:note:{i}'.encode())[:8].upper()} for i,x in enumerate(rows) if len(x)>2 and x[2]};note_ids=set(int(x) for x in re.findall(rb'<w:footnote w:id="(-?\d+)"',foot));nid=max(note_ids)+1
def para(pid,txt,ppr,rpr,extra=''):
 return f'<w:p w14:paraId="{pid}" w14:textId="77777777">{ppr}<w:r>{rpr}<w:t xml:space="preserve">{html.escape(txt)}</w:t></w:r>{extra}</w:p>'
def item(i,typ,t,step=False):
 global nid
 pid=alloc(f'PHYS-Q15:{i}')
 extra=''
 if i in note_info:
  n=note_info[i];assert alloc(f'PHYS-Q15:note:{i}')==n['anchor']
  notes.append(f'<w:footnote w:id="{nid}"><w:p w14:paraId="{n["anchor"]}" w14:textId="77777777">{fp}{reference}<w:r>{fr}<w:t xml:space="preserve"> {html.escape(n["second"])}</w:t></w:r></w:p></w:footnote>')
  extra=reference.replace('<w:footnoteRef/>',f'<w:footnoteReference w:id="{nid}"/>');nid+=1
 if typ=='H' and i==0:ppr,rpr=hp,hr
 elif typ in ('H','SH'):ppr,rpr=hp.replace('w:val="Heading3"','w:val="Normal"').replace('</w:pPr>','<w:outlineLvl w:val="9"/></w:pPr>'),hr.replace('w:val="30"','w:val="28"')
 elif step:ppr,rpr=step_p,sr
 else:ppr,rpr=pp,pr
 return para(pid,t,ppr,rpr,extra)
# Native Fitch continuous scope rails: whole arbitrary-resource arguments, local countermodel/assumptions.
# The texts already mark the formal scope by step numbers. A countermodel may be reused after its local computation.
scope={'internal':[(8,16),(23,27),(42,43),(48,50)],'external':[(11,16)]}
# table subdivisions align book section heading. Create tables only for formal blocks; scope close at first row outside each interval.
bt='<w:tbl><w:tblPr><w:bidiVisual w:val="1"/><w:tblW w:w="10466" w:type="dxa"/><w:jc w:val="right"/><w:tblCellSpacing w:w="0" w:type="dxa"/><w:tblInd w:w="0" w:type="dxa"/><w:tblBorders>'+''.join(f'<w:{x} w:val="nil"/>' for x in ['top','left','bottom','right','insideH','insideV'])+'</w:tblBorders><w:tblLayout w:type="fixed"/><w:tblCellMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="0" w:type="dxa"/></w:tblCellMar><w:tblCaption w:val="PHYS-Q15"/></w:tblPr><w:tblGrid><w:gridCol w:w="240"/><w:gridCol w:w="240"/><w:gridCol w:w="9986"/></w:tblGrid>'
empty='<w:p><w:pPr><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr></w:p>'
def cell(width,rail,bot,body):
 bo=''.join(f'<w:{x} w:val="single" w:sz="5" w:color="555555" w:space="0"/>' if (x=='right' and rail) or (x=='bottom' and bot) else f'<w:{x} w:val="nil"/>' for x in ['top','left','bottom','right','insideH','insideV'])
 return f'<w:tc><w:tcPr><w:tcW w:w="{width}" w:type="dxa"/><w:tcBorders>{bo}</w:tcBorders><w:vAlign w:val="top"/></w:tcPr>{body}</w:tc>'
notes=[];out=[];in_table=False;mode='internal';records=[]
for i,line in enumerate(rows):
 typ,txt=line[:2]
 if typ=='H' and txt=='النقد الخارجي من أصول الكتاب':mode='external'
 if typ!='S':
  if in_table:out.append('</w:tbl>');in_table=False
  out.append(item(i,typ,txt))
 else:
  if not in_table:out.append(bt);in_table=True
  n=int(txt.split(' ')[0]);active=[q for q in scope[mode] if q[0]<=n<q[1]]
  depth=len(active);opening=[j for j,q in enumerate(active) if q[0]==n]
  pos=opening[-1] if opening else 99
  body=item(i,typ,txt,True)
  out.append('<w:tr><w:trPr><w:cantSplit/></w:trPr>'+cell(240,depth>=1,pos<=0,empty)+cell(240,depth>=2,pos<=1,empty)+cell(9986,False,bool(opening),body)+'</w:tr>')
  records.append(dict(row=i,mode=mode,step=n,depth=depth,open=opening))
if in_table:out.append('</w:tbl>')
ins=''.join(out).encode();fins=''.join(notes).encode();pos=b.start();fpos=foot.rindex(b'</w:footnotes>')
doc2=doc[:pos]+ins+doc[pos:];foot2=foot[:fpos]+fins+foot[fpos:]
assert doc2[:pos]+doc2[pos+len(ins):]==doc
assert foot2[:fpos]+foot2[fpos+len(fins):]==foot
for x in [doc2,foot2]:E.fromstring(x)
dest=d/'physics-native-pilot.docx'
with zipfile.ZipFile(dest,'w') as w:
 for info in z.infolist():w.writestr(copy.copy(info),doc2 if info.filename=='word/document.xml' else foot2 if info.filename=='word/footnotes.xml' else z.read(info.filename))
with zipfile.ZipFile(dest) as w:
 assert w.testzip() is None
 assert all(w.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
(d/'insert-document.xml').write_bytes(ins);(d/'insert-footnotes.xml').write_bytes(fins)
plan=dict(base_sha=sha(base.read_bytes()),candidate_sha=sha(dest.read_bytes()),document_pos=pos,footnote_pos=fpos,document_before=sha(doc),document_after=sha(doc2),footnote_before=sha(foot),footnote_after=sha(foot2),insertion_sha=sha(ins),note_insertion_sha=sha(fins),source_anchor={'after':'0AA2A104','before':'4313AB85'},rows=len(rows),steps=len(records),notes=len(notes),paraIds=pids,fitch=records,inverse_exact=True)
(d/'native-manifest.json').write_text(json.dumps(plan,ensure_ascii=False,indent=2));print(plan['candidate_sha'],len(records),len(notes),len(pids))
