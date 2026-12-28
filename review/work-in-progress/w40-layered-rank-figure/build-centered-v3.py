#!/usr/bin/env python3
"""W40 editable VML wrapped rank figure; preserve original Word body bytes."""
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
 source='58D6D2FF';nextid='07F759EA';end='56CB95EF'
 p=by[source];assert p.getparent() is body and p.getnext() is by[nextid] and by[nextid].getnext() is by[end]
 assert not txt(by[nextid]).strip()
 assert b'W40Rank_' not in doc
 used=set(by);newids=[]
 def fresh(k):
  q=sha(('W40RANK:'+str(k)).encode())[:8].upper();assert q not in used,q;used.add(q);newids.append(q);return q
 def raw(k):
  m=re.search(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',doc,re.S);assert m,k;return m
 fmt=lambda v:format(v,'g')
 font='Noto Naskh Arabic'
 def label(id,x,y,w,h,t,size=20,bold=False):
  b='<w:b/><w:bCs/>' if bold else ''
  rp=f'<w:rPr><w:rFonts w:ascii="{font}" w:hAnsi="{font}" w:cs="{font}" w:eastAsia="{font}"/>{b}<w:color w:val="000000"/><w:sz w:val="{size}"/><w:szCs w:val="{size}"/><w:rtl/><w:cs/><w:lang w:bidi="ar-SA"/></w:rPr>'
  return f'<v:rect id="W40Rank_{id}" style="position:absolute;left:{fmt(x)};top:{fmt(y)};width:{fmt(w)};height:{fmt(h)}" stroked="f" filled="f"><v:textbox inset="0pt,0pt,0pt,0pt"><w:txbxContent><w:p><w:pPr><w:pStyle w:val="Normal"/><w:bidi w:val="1"/><w:snapToGrid w:val="0"/><w:spacing w:before="0" w:after="0" w:line="{size*12}" w:lineRule="exact"/><w:ind w:left="0" w:right="0" w:firstLine="0"/><w:jc w:val="center"/>{rp}</w:pPr><w:r>{rp}<w:t xml:space="preserve">{html.escape(t)}</w:t></w:r></w:p></w:txbxContent></v:textbox></v:rect>'
 def line(id,x1,y1,x2,y2,arrow=False):
  return f'<v:line id="W40Rank_{id}" style="position:absolute" from="{fmt(x1)},{fmt(y1)}" to="{fmt(x2)},{fmt(y2)}" strokecolor="#000000" strokeweight=".7pt"><v:stroke endarrow="{"block" if arrow else "none"}" endarrowlength="short" endarrowwidth="narrow"/></v:line>'
 # Compact symmetric native ellipses centered as a standalone figure.
 labels=['إمكان العلاقة *','العلاقة الصورية **','الجهة المحفوظة ***','التكرار ****','الكلي الصوري *****']
 widths=[172,194,216,238,260];cx=140;start=22;dh=32;gap=8;shapes=[]
 for j in range(4):
  yy=start+j*(dh+gap)+dh
  shapes.append(line('neck'+str(j),cx,yy,cx,yy+gap,True))
 for j,(w,t) in enumerate(zip(widths,labels)):
  x=cx-w/2;y=start+j*(dh+gap)
  shapes.append(f'<v:oval id="W40Rank_layer{j}" style="position:absolute;left:{fmt(x)};top:{fmt(y)};width:{fmt(w)};height:{dh}" strokecolor="#000000" strokeweight=".75pt" fillcolor="#FFFFFF"/>')
  shapes.append(label('label'+str(j),x+10,y+5,w-20,23,t,20))
 shapes.append(label('title',8,0,264,20,'رتب الكلي الصوري',23,True))
 shapes.append(label('legend',5,218,270,17,'السهم من الشرط إلى المشروط',18))
 group='<v:group xmlns:v="urn:schemas-microsoft-com:vml" xmlns:o="urn:schemas-microsoft-com:office:office" id="W40Rank_group" style="position:relative;width:280pt;height:240pt" coordorigin="0,0" coordsize="280,240">'+''.join(shapes)+'</v:group>'
 figid=fresh('figure')
 fig=f'<w:p xmlns:w="{W[1:-1]}" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml" w14:paraId="{figid}"><w:pPr><w:keepNext/><w:keepLines/><w:spacing w:before="0" w:after="20" w:line="4920" w:lineRule="exact"/><w:jc w:val="center"/></w:pPr><w:r><w:pict>{group}</w:pict></w:r></w:p>'.encode()
 # Native Qabli0 source table, reusing its exact 2-column style.
 oldtab=by['7AF70020'].getprevious()
 tab=copy.deepcopy(next(t for t in oldtab.iter(W+'tbl') if len(t.findall(W+'tr'))>=2 and txt(t.findall(W+'tr')[0])=='الرمزالمستند'))
 rows=tab.findall(W+'tr');head=copy.deepcopy(rows[0]);sample=copy.deepcopy(rows[1])
 for row in rows:tab.remove(row)
 values=[('الرمز','المستند'),('*','الوصل ٤٠، الخطوة ٣٢: سبق إمكان العلاقة على تحقق أطرافها الحسية.'),('**','الوصل ٤٠، الخطوة ٢٣: توقف الجهة المحفوظة في التكرار على العلاقة الصورية.'),('***','الوصل ٤٠، الخطوة ١٥: توقف التكرار على جهة واحدة محفوظة.'),('****','الوصل ٤٠، الخطوة ٨: توقف الكلي رتبة على التكرار.'),('*****','الوصل ٤٠، الخطوة ٤٢: تأخر الكلي الصوري رتبة عن إمكان العلاقة.')]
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
 cue='يراجع التنبيه في صدر الكتاب المتعلق بالرسوم التوضيحية. ترتيب الرسم بحسب التوقف في جهة الصورية والتكرار، ولا دلالة لسعة طبقاته.'
 # Reuse ordinary paragraph styling but keep this short figure note outside proof-explanation.
 note=copy.deepcopy(by['38D99F09']);note.set(A,fresh('note'))
 for k in list(note.attrib):
  if k.endswith('textId'):note.attrib.pop(k)
 for k in list(note):
  if k.tag!=W+'pPr':note.remove(k)
 r=E.SubElement(note,W+'r');r.append(copy.deepcopy(rpr));E.SubElement(r,W+'t').text=cue
 ins=fig+E.tostring(tab,encoding='utf-8')+E.tostring(note,encoding='utf-8')
 at=raw(end).start();new=doc[:at]+ins+doc[at:];assert new[:at]+new[at+len(ins):]==doc
 rr=E.fromstring(new,parser=E.XMLParser(huge_tree=True));pp=next(x for x in rr.iter(W+'p') if x.get(A)==figid);gg=next(pp.iter(V+'group'))
 assert len(list(gg.iter(V+'oval')))==5 and len(list(gg.iter(V+'line')))==4
 with ZipFile(dest,'w') as out:
  out.comment=z.comment
  for fi in z.infolist():out.writestr(copy.copy(fi),new if fi.filename=='word/document.xml' else z.read(fi.filename))
 with ZipFile(dest) as out:
  assert out.testzip() is None and all(out.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 report={'base_sha256':a.base_sha,'candidate_sha256':sha(dest.read_bytes()),'anchor':figid,'after':source,'table_before':end,'new_paraIds':newids,'figure_labels':labels,'source_values':values,'wrapped':False,'inverse_exact':True,'source_document_sha256':sha(doc),'candidate_document_sha256':sha(new),'notice':cue,'visual_check':'PENDING: verify centered editable outlines, labels and table in rendered Word/PDF'}
 (dest.parent/(dest.name+'.report.json')).write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps(report,ensure_ascii=False))
