#!/usr/bin/env python3
"""Qabli0 editable Euler categorical figure; preserve original Word body bytes."""
import argparse,copy,hashlib,html,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
P=argparse.ArgumentParser();P.add_argument('--base',required=True);P.add_argument('--output',required=True);P.add_argument('--base-sha',required=True);a=P.parse_args()
base=Path(a.base);dest=Path(a.output);assert base.resolve()!=dest.resolve() and not dest.exists()
sha=lambda x:hashlib.sha256(x).hexdigest()
assert sha(base.read_bytes())==a.base_sha
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';V='{urn:schemas-microsoft-com:vml}';X='{urn:schemas-microsoft-com:office:word}'
def txt(e):return ''.join(t.text or '' for t in e.iter(W+'t'))
locks=json.loads((Path(__file__).parent/'source-locks.json').read_text())
with ZipFile(base) as z:
 doc=z.read('word/document.xml');root=E.fromstring(doc,parser=E.XMLParser(huge_tree=True));body=root.find(W+'body')
 by={x.get(A):x for x in root.iter(W+'p') if x.get(A)}
 for k,v in locks['locks'].items():
  assert k in by and sha(txt(by[k]).encode())==v['text_sha256'],('Source changed: reverify actual exact role before authorizing new lock',k)
 source='76E100B0';end='76E100B1'
 p=by[source];assert p.getparent() is body and p.getnext() is by[end]
 assert b'Q0Euler_' not in doc
 used=set(by);newids=[]
 def fresh(k):
  q=sha(('Q0EULER:'+str(k)).encode())[:8].upper();assert q not in used,q;used.add(q);newids.append(q);return q
 def raw(k):
  m=re.search(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',doc,re.S);assert m,k;return m
 fmt=lambda v:format(v,'g')
 font='Noto Naskh Arabic'
 def label(id,x,y,w,h,t,size=20,bold=False):
  b='<w:b/><w:bCs/>' if bold else ''
  rp=f'<w:rPr><w:rFonts w:ascii="{font}" w:hAnsi="{font}" w:cs="{font}" w:eastAsia="{font}"/>{b}<w:color w:val="000000"/><w:sz w:val="{size}"/><w:szCs w:val="{size}"/><w:rtl/><w:cs/><w:lang w:bidi="ar-SA"/></w:rPr>'
  return f'<v:rect id="Q0Euler_{id}" style="position:absolute;left:{fmt(x)};top:{fmt(y)};width:{fmt(w)};height:{fmt(h)}" stroked="f" filled="f"><v:textbox inset="0pt,0pt,0pt,0pt"><w:txbxContent><w:p><w:pPr><w:pStyle w:val="Normal"/><w:bidi w:val="1"/><w:snapToGrid w:val="0"/><w:spacing w:before="0" w:after="0" w:line="{size*12}" w:lineRule="exact"/><w:ind w:left="0" w:right="0" w:firstLine="0"/><w:jc w:val="center"/>{rp}</w:pPr><w:r>{rp}<w:t xml:space="preserve">{html.escape(t)}</w:t></w:r></w:p></w:txbxContent></v:textbox></v:rect>'
 def oval(id,cx,cy,r,witness=False):
  return f'<v:oval id="Q0Euler_{id}" style="position:absolute;left:{fmt(cx-r)};top:{fmt(cy-r)};width:{fmt(2*r)};height:{fmt(2*r)}" strokecolor="#000000" strokeweight=".75pt" filled="{"t" if witness else "f"}" fillcolor="#000000"/>'
 BW,BH=480,260;shapes=[]
 labels=['A: الموجبة الكلية *','E: السالبة الكلية **','I: الموجبة الجزئية ***','O: السالبة الجزئية ****','AAA: الشكل الأول *****','AAI: بشرط وجود ص ******','AAI: شاهد النقض *******']
 shapes.append(label('title',0,0,480,19,'تمثيل شروط القضايا الحملية والقياس',24,True))
 for j,cx in enumerate([420,300,180,60]):
  shapes.append(label('t'+str(j),cx-59,22,118,18,labels[j],19,True))
  cy=72
  if j==0:
   shapes.extend([oval('A_P',cx,cy,32),oval('A_S',cx,cy+4,15),label('A_Pt',cx-10,42,20,12,'م',20),label('A_St',cx-10,69,20,12,'ص',20)])
  elif j==1:
   shapes.extend([oval('E_P',cx-25,cy,21),oval('E_S',cx+25,cy,21),label('E_Pt',cx-35,65,20,12,'م',20),label('E_St',cx+15,65,20,12,'ص',20)])
  else:
   typ='I' if j==2 else 'O'
   shapes.extend([oval(typ+'_P',cx-15,cy,26),oval(typ+'_S',cx+15,cy,26),label(typ+'_Pt',cx-34,56,18,12,'م',20),label(typ+'_St',cx+16,56,18,12,'ص',20)])
   dx=cx if j==2 else cx+28
   shapes.extend([oval(typ+'_w',dx,cy+7,2,True),label(typ+'_wt',dx-7,cy+10,14,12,'ع',17)])
  shapes.append(label('foot'+str(j),cx-59,105,118,18,['ص ⊆ م','ص ∩ م = ∅','ع ∈ ص ∩ م','ع ∈ ص ∖ م'][j],19))
 for j,cx in enumerate([400,240,80]):
  shapes.append(label('btitle'+str(j),cx-78,128,156,18,labels[4+j],19,True))
  cy=193
  if j<2:
   typ='AAA' if j==0 else 'AAI'
   shapes.extend([oval(typ+'_K',cx,cy,43),oval(typ+'_M',cx,cy+3,31),oval(typ+'_S',cx,cy+6,16),label(typ+'_Kt',cx-9,151,18,12,'ك',19),label(typ+'_Mt',cx-9,167,18,12,'و',19),label(typ+'_St',cx-8,191,16,12,'ص',19)])
   if j==1:shapes.extend([oval('AAI_w',cx+6,cy+12,2,True),label('AAI_wt',cx+6,cy+8,14,12,'ع',16)])
  else:
   shapes.extend([oval('C_MK',cx,cy,36),label('C_MKt',cx-45,153,90,14,'و = ك = {ع}',19),oval('C_w',cx,cy,2,True),label('C_wt',cx+5,cy-4,14,12,'ع',18),label('C_empty',cx-55,232,110,14,'ص = ∅',19)])
  if j<2:shapes.append(label('bfoot'+str(j),cx-75,238,150,16,'ص ⊆ و ⊆ ك' if j==0 else 'ع ∈ ص ؛ ص ⊆ و ⊆ ك',19))
 group=f'<v:group xmlns:v="urn:schemas-microsoft-com:vml" xmlns:o="urn:schemas-microsoft-com:office:office" id="Q0Euler_group" style="position:relative;width:{BW}pt;height:{BH}pt" coordorigin="0,0" coordsize="{BW},{BH}">'+''.join(shapes)+'</v:group>'
 figid=fresh('figure')
 fig=f'<w:p xmlns:w="{W[1:-1]}" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml" w14:paraId="{figid}"><w:pPr><w:keepNext/><w:keepLines/><w:spacing w:before="0" w:after="20" w:line="{BH*20+120}" w:lineRule="exact"/><w:jc w:val="center"/></w:pPr><w:r><w:pict>{group}</w:pict></w:r></w:p>'.encode()
 # Native Qabli0 source table, reusing its exact 2-column style.
 oldtab=by['7AF70020'].getprevious()
 tab=copy.deepcopy(next(t for t in oldtab.iter(W+'tbl') if len(t.findall(W+'tr'))>=2 and txt(t.findall(W+'tr')[0])=='الرمزالمستند'))
 rows=tab.findall(W+'tr');head=copy.deepcopy(rows[0]);sample=copy.deepcopy(rows[1])
 for row in rows:tab.remove(row)
 values=[('الرمز','المستند'),('*','قبلي ٠، حجية المنطق، ت٣: الكلية الموجبة تمنع فرد الموضوع الخارج عن المحمول.'),('**','قبلي ٠، حجية المنطق، المبرهنة ٥، الخطوة ٤: السالبة الكلية تمنع شاهد اجتماع العضويتين.'),('***','قبلي ٠، حجية المنطق، المبرهنة ٥، الخطوة ٤: الموجبة الجزئية تطلب شاهد الاجتماع.'),('****','قبلي ٠، حجية المنطق، المبرهنة ٥، الخطوة ٢: السالبة الجزئية تطلب فرد الموضوع خارج المحمول.'),('*****','قبلي ٠، حجية المنطق، جدول المبرهنة ٧، الشكل الأول، العمود الأول؛ الخطوة ١١.'),('******','قبلي ٠، حجية المنطق، جدول المبرهنة ٧، الشكل الأول، العمود الثاني؛ الخطوة ١١.'),('*******','قبلي ٠، حجية المنطق، المبرهنة ٧، الخطوة ١٢: شاهد النقض عند تخلف شرط الاجتماع.')]
 rpr=E.fromstring(f'<w:rPr xmlns:w="{W[1:-1]}"><w:rFonts w:ascii="{font}" w:hAnsi="{font}" w:cs="{font}"/><w:color w:val="000000"/><w:sz w:val="20"/><w:szCs w:val="20"/><w:rtl/></w:rPr>')
 for i,vals in enumerate(values):
  row=copy.deepcopy(head if i==0 else sample);pr=row.find(W+'trPr')
  if pr is None:pr=E.Element(W+'trPr');row.insert(0,pr)
  if pr.find(W+'cantSplit') is None:E.SubElement(pr,W+'cantSplit')
  for j,(tc,v) in enumerate(zip(row.findall(W+'tc'),vals)):
   pp=tc.find(W+'p');assert len(tc.findall(W+'p'))==1
   pp.set(A,fresh(f'table-{i}-{j}'))
   for key in list(pp.attrib):
    if key.endswith('textId'):pp.attrib.pop(key)
   for k in list(pp):
    if k.tag!=W+'pPr':pp.remove(k)
   ppr=pp.find(W+'pPr')
   if ppr is None:ppr=E.Element(W+'pPr');pp.insert(0,ppr)
   kn=ppr.find(W+'keepNext')
   if kn is None:kn=E.SubElement(ppr,W+'keepNext')
   kn.set(W+'val','1')
   sp=ppr.find(W+'spacing')
   if sp is None:sp=E.SubElement(ppr,W+'spacing')
   for key,val in [('before','0'),('after','0'),('line','240'),('lineRule','exact')]:sp.set(W+key,val)
   rr=E.SubElement(pp,W+'r');rr.append(copy.deepcopy(rpr));E.SubElement(rr,W+'t').text=v
  tab.append(row)
 sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
 tw=tab.find(W+'tblPr/'+W+'tblW');tw.set(W+'w',str(width));tw.set(W+'type','dxa')
 cols=tab.find(W+'tblGrid').findall(W+'gridCol');assert len(cols)==2
 for col,w in zip(cols,[1600,width-1600]):col.set(W+'w',str(w))
 for rr in tab.findall(W+'tr'):
  for tc,w in zip(rr.findall(W+'tc'),[1600,width-1600]):
   cw=tc.find(W+'tcPr/'+W+'tcW');cw.set(W+'w',str(w));cw.set(W+'type','dxa')
 cue='يراجع التنبيه في صدر الكتاب المتعلق بالرسوم التوضيحية. ص للموضوع أو الأصغر، م للمحمول، و للأوسط، ك للأكبر، وع للفرد الشاهد. الاحتواء في الرسم غير مشروط بصرامته، والمساحات غير الموسومة بشاهد لا تقتضي وجود أفراد فيها، وقد يخلو امتداد الحد أو يتساوى مع امتداد آخر. في شاهد النقض الأخير تصدق مقدمتا AAI وتكذب النتيجة الجزئية لخلو الأصغر.'
 # Reuse ordinary paragraph styling but keep this short figure note outside proof-explanation.
 note=copy.deepcopy(by['7AF70020']);note.set(A,fresh('note'))
 for k in list(note.attrib):
  if k.endswith('textId'):note.attrib.pop(k)
 for k in list(note):
  if k.tag!=W+'pPr':note.remove(k)
 r=E.SubElement(note,W+'r');r.append(copy.deepcopy(rpr));E.SubElement(r,W+'t').text=cue
 ins=fig+E.tostring(tab,encoding='utf-8')+E.tostring(note,encoding='utf-8')
 at=raw(end).start();new=doc[:at]+ins+doc[at:];assert new[:at]+new[at+len(ins):]==doc
 rr=E.fromstring(new,parser=E.XMLParser(huge_tree=True));pp=next(x for x in rr.iter(W+'p') if x.get(A)==figid);gg=next(pp.iter(V+'group'))
 assert len(list(gg.iter(V+'oval')))==19
 # explicit witness dots only four: I, O, AAI valid, AAI countermodel.
 assert len([x for x in gg.iter(V+'oval') if x.get('filled')=='t'])==4
 with ZipFile(dest,'w') as out:
  out.comment=z.comment
  for fi in z.infolist():out.writestr(copy.copy(fi),new if fi.filename=='word/document.xml' else z.read(fi.filename))
 with ZipFile(dest) as out:
  assert out.testzip() is None and all(out.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 report={'base_sha256':a.base_sha,'candidate_sha256':sha(dest.read_bytes()),'anchor':figid,'after':source,'table_before':end,'new_paraIds':newids,'figure_labels':labels,'source_values':values,'wrapped':False,'inverse_exact':True,'source_document_sha256':sha(doc),'candidate_document_sha256':sha(new),'notice':cue,'visual_check':'PENDING: verify native outlines, witness positions and table no overlap in rendered Word/PDF'}
 (dest.parent/(dest.name+'.report.json')).write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps(report,ensure_ascii=False))
