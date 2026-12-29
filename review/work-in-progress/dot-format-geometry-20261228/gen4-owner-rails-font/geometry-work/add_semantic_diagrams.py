#!/usr/bin/env python3
"""Native VML figures: fit 3 existing width-overflow figures to A4 text bounds,
and add a source-locked W30 explanatory geometry. No source text removed."""
import copy,re,json,hashlib,argparse
from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';V='{urn:schemas-microsoft-com:vml}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
q=lambda t:W+t
H=lambda b:hashlib.sha256(b).hexdigest()
def text(p): return ''.join(x.text or '' for x in p.iter(q('t')))
def child(parent,tag,**at):
 e=E.SubElement(parent,q(tag))
 for k,v in at.items():e.set(q(k),str(v))
 return e
def para(t,aid=None,size=24,bold=False,keep=False,spacing=320):
 p=E.Element(q('p'))
 if aid:p.set(A,aid)
 pp=child(p,'pPr');child(pp,'pStyle',val='Normal');child(pp,'bidi',val=1)
 if keep:child(pp,'keepNext',val=1)
 child(pp,'keepLines',val=1);child(pp,'snapToGrid',val=0);child(pp,'spacing',before=0,after=0,line=spacing,lineRule='exact');child(pp,'ind',left=0,right=0,firstLine=0);child(pp,'jc',val='center')
 r=child(p,'r');rp=child(r,'rPr');child(rp,'rFonts',ascii='Amiri',hAnsi='Amiri',cs='Amiri',eastAsia='Amiri')
 if bold:child(rp,'b');child(rp,'bCs')
 child(rp,'color',val='000000');child(rp,'sz',val=size);child(rp,'szCs',val=size);child(rp,'rtl');child(rp,'cs');child(rp,'lang',bidi='ar-SA')
 child(r,'t').text=t
 return p
def label(g,key,t,x,y,w,h,size=24,bold=False,body_label=False):
 rect=E.SubElement(g,V+'rect',id='Sayalan_'+key,style=f'position:absolute;left:{x};top:{y};width:{w};height:{h}',stroked='f',filled='f')
 box=E.SubElement(rect,V+'textbox',inset='1pt,1pt,1pt,1pt')
 tx=child(box,'txbxContent');p=para(t,size=size,bold=bold,spacing=320 if body_label else (300 if size>=24 else 280));tx.append(p)
 if body_label:p.find('.//'+q('szCs')).set(q('val'),'27')
def line(g,key,x1,y1,x2,y2,arrow=True,weight='1.0pt'):
 e=E.SubElement(g,V+'line',id='Sayalan_'+key,style='position:absolute',attrib={'from':f'{x1},{y1}','to':f'{x2},{y2}'},strokecolor='#000000',strokeweight=weight)
 E.SubElement(e,V+'stroke',endarrow='block' if arrow else 'none',endarrowlength='short',endarrowwidth='narrow')
def diagram():
 p=para('', '7EF10002',keep=True,spacing=4900);r=p.find(q('r'));r.clear();pic=child(r,'pict')
 g=E.SubElement(pic,V+'group',nsmap={'v':V[1:-1]},id='Figure_SayalanAspects',style='position:relative;width:374pt;height:238pt',coordorigin='0,0',coordsize='374,238')
 # Upper bifurcation and lower convergence; lines express division of consideration, not temporal causation.
 line(g,'root-right',187,24,280,48)
 line(g,'root-left',187,24,94,48)
 line(g,'r1',280,76,326,106,weight='0.9pt');line(g,'r2',280,76,233,106,weight='0.9pt')
 line(g,'l1',94,76,47,106,weight='0.9pt');line(g,'l2',94,76,141,106,weight='0.9pt')
 for i,x in enumerate([47,141,233,326]):
  line(g,'merge'+str(i),x,145,187,174,arrow=False,weight='0.9pt')
 line(g,'final',187,190,187,211)
 label(g,'root','السيلان',137,2,100,22,28,True)
 label(g,'right','من جهة الوجود',209,48,142,28,25,True)
 label(g,'left','من جهة الظهور',23,48,142,28,25,True)
 label(g,'r1label','فعلية التحقق',280,106,90,40,24,body_label=True)
 label(g,'r2label','الحمل الشائع',187,106,92,40,24,body_label=True)
 label(g,'l1label','قوّة الظهور',1,106,92,40,24,body_label=True)
 label(g,'l2label','صلوح ظهور مخصوص',94,106,92,40,24,body_label=True)
 label(g,'merge','اختلاف جهة الأخذ',102,174,170,20,25,True)
 label(g,'final_label','امتناع التناقض بين القوّة والفعلية',27,211,320,25,25,True)
 return p
def main(a):
 with ZipFile(a.src) as z:
  raw=z.read('word/document.xml');root=E.fromstring(raw);body=root.find(q('body'));pre=H(E.tostring(root,method='c14n'));by={p.get(A):p for p in root.iter(q('p')) if p.get(A)}
  # Original text and figure identity locked. 480pt originals extend over new body width.
  changes=[]
  for aid,gid in [('B102F8F4','Q0Euler_group'),('7ACB000B','Figure_CausalityTree'),('F391EB5A','W40Rank_group')]:
   p=by[aid];old=copy.deepcopy(p);g=next(p.iter(V+'group'));assert g.get('id')==gid
   m=re.fullmatch(r'position:relative;width:480pt;height:(\d+)pt',g.get('style'));assert m
   # Proportional width & height preserves circles and all geometry. Reflow text within scaled boxes.
   ht=int(m.group(1));newht=(340 if gid=='Figure_CausalityTree' else round(ht*374/480));g.set('style',f'position:relative;width:374pt;height:{newht}pt')
   sp=p.find(q('pPr')+'/'+q('spacing'));sp.set(q('line'),str((newht+5)*20))
   # Give each causal row additional vertical space, retaining all labels.
   # Ellipse rank diagram title requires separation from the top ellipse.
   if gid=='W40Rank_group':
    title=next(x for x in g if x.get('id')=='W40Rank_title')
    title.set('style','position:absolute;left:108;top:-5;width:264;height:20')
   for rp in g.iter(q('rPr')):
    for size in ['sz','szCs']:
     e=rp.find(q(size))
     if e is not None:
      v=int(e.get(q('val')));e.set(q('val'),str(max(14,round(v*.83))))
   for s in g.iter(q('spacing')):
    if s.get(q('lineRule'))=='exact' and s.get(q('line')):s.set(q('line'),str(round(int(s.get(q('line')))*.83)))
   assert text(old)==text(p)
   changes.append((p,old))
  locks={'7FCDBEE8':'السيلان من جهة الوجود','19F04513':'السيلان بالقوة من حيث الظهور','3196AB9E':'السيلان بالفعل من حيث الوجود','3567B9F4':'فالسيلان بالقوة','29855889':'فالسيلان بالفعل','1F59F5E3':'فامتنع فرض التناقض','6F80718A':'اختلاف الجهة','2039B46A':'فبقاء إمكان','10F1EDBA':'ملحق الاعتراضات'}
  for aid,s in locks.items():assert s in text(by[aid]),(aid,text(by[aid]))
  last=by['2039B46A'];nxt=by['10F1EDBA'];assert last.getparent() is body and nxt.getparent() is body and last.getnext() is nxt
  ids=['7EF10001','7EF10002','7EF10003'];assert not any(i in by for i in ids)
  new=[para('رسم ـ جهتا أخذ السيلان',ids[0],bold=True,keep=True,spacing=340),diagram(),para('الاستناد: الوصل ٣٠، التعريف ٥، والتعريفان ١١ و١٢، والخطوات ٤٤ و٦٨ و٨٠ و٨٦. تتناول خطوط الرسم جهات أخذ السيلان في الحكم؛ وهي بيان لتقسيم الاعتبار.',ids[2],size=22,spacing=320)]
  ix=body.index(nxt)
  for k,p in enumerate(new):body.insert(ix+k,p)
  xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  # Exact inverse all original XML including source content, math and para IDs.
  for p in new:body.remove(p)
  for p,old in changes:p.getparent().replace(p,old)
  after=H(E.tostring(root,method='c14n'));assert pre==after,(pre,after)
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),xml if i.filename=='word/document.xml' else z.read(i.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  report={'source_sha':H(a.src.read_bytes()),'output_sha':H(a.out.read_bytes()),'exact_canonical_inverse':pre,'widths':'480pt→374pt; circles/ellipses aspect locked, causality vertical flow expanded','resized_ids':[x[1].get(A)for x in changes],'inserted_ids':ids,'source_locks':locks,'other_zip_parts_exact':True};a.out.with_suffix('.diagrams.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('out',type=Path);a=p.parse_args();assert not a.out.exists();main(a)
