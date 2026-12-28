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
 # Flared, curved, individually editable outlines; all absolute positions belong to the group.
 # Width visually differentiates tiers only; no quantity, chronology, inclusion or ontic hierarchy.
 labels=['إمكان العلاقة *','العلاقة الصورية **','الجهة المحفوظة ***','التكرار ****','الكلي الصوري *****']
 widths=[114,134,152,174,194];cx=110;start=26;dh=31;gap=6;total=214
 shapes=[]
 # narrow connecting strokes occupy the blank necks, never text
 for j in range(4):
  yy=start+j*(dh+gap)+dh
  shapes.append(line('neck'+str(j),cx,yy,cx,yy+gap,True))
 for j,(w,t) in enumerate(zip(widths,labels)):
  x=cx-w/2;y=start+j*(dh+gap)
  # Local coordinates preserve editable outline geometry per level.
  path='m 280,8 c 410,0,590,0,720,8 c 730,95,950,152,995,239 c 935,329,65,329,5,239 c 50,152,270,95,280,8 x e'
  shapes.append(f'<v:shape id="W40Rank_layer{j}" style="position:absolute;left:{fmt(x)};top:{fmt(y)};width:{fmt(w)};height:{dh}" coordorigin="0,0" coordsize="1000,340" path="{path}" strokecolor="#000000" strokeweight=".7pt" fillcolor="#FFFFFF"><v:fill color="#FFFFFF"/></v:shape>')
  shapes.append(label('label'+str(j),x+5,y+12,w-10,15,t,19))
 shapes.append(label('title',8,2,204,18,'رتب الكلي الصوري',23,True))
 shapes.append(label('legend',5,205,210,12,'السهم من الشرط إلى المشروط',18))
 wrap='<w10:wrap type="square" side="right" anchorx="margin" anchory="text"/>'
 group=f'<v:group xmlns:v="urn:schemas-microsoft-com:vml" xmlns:o="urn:schemas-microsoft-com:office:office" xmlns:w10="urn:schemas-microsoft-com:office:word" id="W40Rank_group" o:allowoverlap="f" style="position:absolute;margin-left:0pt;margin-top:0pt;width:220pt;height:220pt;z-index:251659264;mso-position-horizontal:left;mso-position-horizontal-relative:margin;mso-position-vertical:top;mso-position-vertical-relative:paragraph;mso-wrap-style:square;mso-wrap-distance-left:6pt;mso-wrap-distance-right:10pt;mso-wrap-distance-top:4pt;mso-wrap-distance-bottom:8pt" coordorigin="0,0" coordsize="220,220">'+''.join(shapes)+wrap+'</v:group>'
 run=('<w:r><w:pict>'+group+'</w:pict></w:r>').encode()
 oldpara=raw(source).group();pos=oldpara.index(b'</w:pPr>')+len(b'</w:pPr>');newpara=oldpara[:pos]+run+oldpara[pos:]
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
 ins=E.tostring(tab,encoding='utf-8')+E.tostring(note,encoding='utf-8')
 at=raw(end).start();m=raw(source);assert m.end()<at
 new=doc[:m.start()]+newpara+doc[m.end():at]+ins+doc[at:]
 inverse=new[:m.start()]+oldpara+new[m.start()+len(newpara):at+len(run)]+new[at+len(run)+len(ins):]
 assert inverse==doc
 rr=E.fromstring(new,parser=E.XMLParser(huge_tree=True));pp=next(x for x in rr.iter(W+'p') if x.get(A)==source)
 # Verify unchanged original paragraph text by excluding only new editable label content.
 assert ''.join(t.text or '' for t in pp.iter(W+'t') if not any(q.tag==V+'group' for q in t.iterancestors()))==txt(p)
 gg=next(pp.iter(V+'group'));assert len(list(gg.iter(V+'shape')))==5 and len(list(gg.iter(V+'line')))==4
 wa=next(gg.iter(X+'wrap'));assert wa.get('type')=='square' and wa.get('side')=='right'
 with ZipFile(dest,'w') as out:
  out.comment=z.comment
  for fi in z.infolist():out.writestr(copy.copy(fi),new if fi.filename=='word/document.xml' else z.read(fi.filename))
 with ZipFile(dest) as out:
  assert out.testzip() is None and all(out.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 report={'base_sha256':a.base_sha,'candidate_sha256':sha(dest.read_bytes()),'anchor':source,'table_before':end,'new_paraIds':newids,'figure_labels':labels,'source_values':values,'wrapped':True,'inverse_exact':True,'source_document_sha256':sha(doc),'candidate_document_sha256':sha(new),'notice':cue,'visual_check':'PENDING: verify wrap and no overlap in rendered Word/PDF'}
 (dest.parent/(dest.name+'.report.json')).write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps(report,ensure_ascii=False))
