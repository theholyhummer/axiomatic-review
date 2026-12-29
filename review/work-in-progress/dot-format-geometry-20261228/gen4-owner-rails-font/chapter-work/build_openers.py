#!/usr/bin/env python3
"""Native chapter opener pages, isolated append-only body insertion at exact existing anchors.
Real public-domain/licensed portraits and original Kant frame asset, separate editable pictures and native curved line. No original heading/ID/section/relations changed."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import argparse,copy,hashlib,json
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A14='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}';A='{http://schemas.openxmlformats.org/drawingml/2006/main}';S='{http://schemas.microsoft.com/office/word/2010/wordprocessingShape}';PIC='{http://schemas.openxmlformats.org/drawingml/2006/picture}';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';PR='{http://schemas.openxmlformats.org/package/2006/relationships}'
DOC='word/document.xml';RELS='word/_rels/document.xml.rels';q=lambda n:W+n;h=lambda x:hashlib.sha256(x).hexdigest();D=Path(__file__).parent
def el(parent,name,val=None,**attr):
 e=E.SubElement(parent,q(name));e.attrib.update({q(k):str(v)for k,v in attr.items()})
 if val is not None:e.set(q('val'),str(val))
 return e
class Factory:
 def __init__(self,ids,docids):
  self.ids=set(ids);self.next=0x7EFE0000;self.drawid=max(docids+[0])+1
 def pid(self):
  while format(self.next,'08X') in self.ids:self.next+=1
  s=format(self.next,'08X');self.ids.add(s);self.next+=1;return s
 def did(self):
  n=self.drawid;self.drawid+=1;return str(n)
 def p(self,text='',font='Amiri',size=26,bold=False,align='right',bidi=True,before=0,after=0,line=280,break_before=False,keep=False):
  p=E.Element(q('p'),attrib={A14:self.pid()});pp=el(p,'pPr')
  if keep:el(pp,'keepNext',1)
  el(pp,'keepLines',1);el(pp,'pageBreakBefore',1 if break_before else 0);el(pp,'bidi',1 if bidi else 0);el(pp,'snapToGrid',0);el(pp,'spacing',before=before,after=after,line=line,lineRule='auto');el(pp,'ind',left=0,right=0,firstLine=0);el(pp,'jc',align)
  if text:
   r=el(p,'r');rp=el(r,'rPr');el(rp,'rFonts',ascii=font,hAnsi=font,eastAsia=font,cs=font);el(rp,'b',1 if bold else 0);el(rp,'bCs',1 if bold else 0);el(rp,'color','000000');el(rp,'sz',size);el(rp,'szCs',size);el(rp,'rtl',1 if bidi else 0);el(rp,'lang',val='ar-SA' if bidi else 'en-US',bidi='ar-SA');el(r,'t').text=text
  return p
def curve(factory,right):
 # A genuine native page-anchored open pair of lines with one rounded corner.
 # Top line reaches the OPPOSITE physical page edge, and the sole vertical reaches the physical bottom.
 r=E.Element(q('r'));dr=el(r,'drawing');wp=E.SubElement(dr,WP+'anchor',nsmap={'wp':WP[1:-1],'a':A[1:-1],'wps':S[1:-1]},distT='0',distB='0',distL='0',distR='0',simplePos='0',relativeHeight='1',behindDoc='1',locked='0',layoutInCell='0',allowOverlap='1')
 E.SubElement(wp,WP+'simplePos',x='0',y='0');ph=E.SubElement(wp,WP+'positionH',relativeFrom='page');E.SubElement(ph,WP+'posOffset').text=str((0 if right else 180)*635)
 pv=E.SubElement(wp,WP+'positionV',relativeFrom='paragraph');E.SubElement(pv,WP+'posOffset').text=str(340*635)
 width=11726*635;height=11600*635;E.SubElement(wp,WP+'extent',cx=str(width),cy=str(height));E.SubElement(wp,WP+'effectExtent',l='0',t='0',r='0',b='0');E.SubElement(wp,WP+'wrapNone')
 E.SubElement(wp,WP+'docPr',id=factory.did(),name='Chapter opener rounded open border');E.SubElement(wp,WP+'cNvGraphicFramePr')
 g=E.SubElement(wp,A+'graphic');gd=E.SubElement(g,A+'graphicData',uri=S[1:-1]);wsp=E.SubElement(gd,S+'wsp');E.SubElement(wsp,S+'cNvSpPr');sp=E.SubElement(wsp,S+'spPr');xf=E.SubElement(sp,A+'xfrm')
 E.SubElement(xf,A+'off',x='0',y='0');E.SubElement(xf,A+'ext',cx=str(width),cy=str(height))
 cg=E.SubElement(sp,A+'custGeom');E.SubElement(cg,A+'avLst');E.SubElement(cg,A+'gdLst');E.SubElement(cg,A+'ahLst');E.SubElement(cg,A+'cxnLst');E.SubElement(cg,A+'rect',l='l',t='t',r='r',b='b')
 pl=E.SubElement(cg,A+'pathLst');path=E.SubElement(pl,A+'path',w='100000',h='100000',fill='none',stroke='1')
 # Encode the reflected path itself. Do not rely on flipH, whose Word/custom-geometry behavior differs.
 px=lambda n:str(n if right else 100000-n)
 mv=E.SubElement(path,A+'moveTo');E.SubElement(mv,A+'pt',x=px(0),y='0')
 li=E.SubElement(path,A+'lnTo');E.SubElement(li,A+'pt',x=px(97000),y='0')
 bez=E.SubElement(path,A+'quadBezTo');E.SubElement(bez,A+'pt',x=px(100000),y='0');E.SubElement(bez,A+'pt',x=px(100000),y='2800')
 li=E.SubElement(path,A+'lnTo');E.SubElement(li,A+'pt',x=px(100000),y='100000')
 E.SubElement(sp,A+'noFill');ln=E.SubElement(sp,A+'ln',w='11000',cap='flat');sf=E.SubElement(ln,A+'solidFill');E.SubElement(sf,A+'srgbClr',val='000000');E.SubElement(wsp,S+'bodyPr')
 return r
def cloned_picture(original,factory,name,newrel=None,scale=3200/5184):
 r=E.Element(q('r'));c=copy.deepcopy(original);r.append(c);wp=next(iter(c));dp=wp.find(WP+'docPr');dp.set('id',factory.did());dp.set('name',name);dp.set('descr',name)
 for x in wp.iter(PIC+'cNvPr'):x.set('id',factory.did());x.set('name',name)
 for x in wp.iter():
  if x.tag in (WP+'extent',A+'ext') and x.get('cx')and x.get('cy'):
   x.set('cx',str(round(int(x.get('cx'))*scale)));x.set('cy',str(round(int(x.get('cy'))*scale)))
  if x.tag==WP+'posOffset'and x.text and x.text.lstrip('-').isdigit():x.text=str(round(int(x.text)*scale))
  if newrel and x.tag==A+'blip'and x.get(R+'embed'):x.set(R+'embed',newrel)
 return r
def table(factory,left_content,right_content):
 t=E.Element(q('tbl'));pr=el(t,'tblPr');el(pr,'bidiVisual',0);el(pr,'tblW',w=7766,type='dxa');el(pr,'jc','center');el(pr,'tblCellSpacing',w=0,type='dxa');el(pr,'tblInd',w=0,type='dxa');bo=el(pr,'tblBorders')
 for k in ('top','left','bottom','right','insideH','insideV'):el(bo,k,'nil')
 el(pr,'tblLayout',type='fixed');mar=el(pr,'tblCellMar')
 for k in ('top','bottom'):el(mar,k,w=0,type='dxa')
 for k in ('left','right'):el(mar,k,w=90,type='dxa')
 el(pr,'tblCaption','ChapterOpenerNative');grid=el(t,'tblGrid');el(grid,'gridCol',w=3883);el(grid,'gridCol',w=3883);tr=el(t,'tr');rp=el(tr,'trPr');el(rp,'cantSplit')
 for content in (left_content,right_content):
  tc=el(tr,'tc');cp=el(tc,'tcPr');el(cp,'tcW',w=3883,type='dxa');el(cp,'vAlign','top')
  for p in content:tc.append(p)
 return t
def main(a):
 rows=json.loads((D/'opener_manifest.json').read_text());manifest=json.loads((D/'portraits/manifest.json').read_text());asset={x['key']:x for x in manifest}
 if a.only:rows=[x for x in rows if x['roman']==a.only];assert len(rows)==1
 with ZipFile(a.source)as z:
  raw=z.read(DOC);root=E.fromstring(raw);body=root.find(q('body'));oldcanon=h(E.tostring(root,method='c14n',exclusive=True));rels0=z.read(RELS);rels=E.fromstring(rels0);oldrels=h(E.tostring(rels,method='c14n',exclusive=True));rids={e.get('Id')for e in rels}
  ids=[p.get(A14)for p in root.iter(q('p'))if p.get(A14)];fac=Factory(ids,[int(e.get('id'))for e in root.iter(WP+'docPr') if (e.get('id')or '').isdigit()])
  byid={p.get(A14):p for p in root.iter(q('p'))if p.get(A14)};frame=statue=None
  for x in root.iter(q('drawing')):
   wp=next(iter(x));dp=wp.find(WP+'docPr')
   if dp is not None:
    if dp.get('name')=='Botanical frame':frame=x
    if dp.get('name')=='Kant statue':statue=x
  assert frame is not None and statue is not None
  newparts={};inserted=[];rnew=[];records=[]
  for j,row in enumerate(rows):
   order=['I','II','III','IV','V','VI'].index(row['roman']);portrait_right=order%2==1
   heading=byid[row['anchor']];assert heading.getparent()is body
   aa=asset[row['portrait']];original=D/'portraits'/f"{row['portrait']}-original.jpg"
   if original.exists():assert h(original.read_bytes())==aa['sha256']
   photo=(D/'portraits'/f"{row['portrait']}-mono.jpg").read_bytes();assert h(photo)==aa['mono_sha256'];rid='rIdOwnerChapterPortrait'+str(order+1);assert rid not in rids;rids.add(rid)
   target='media/chapter-portraits/'+row['portrait']+'.jpg';assert 'word/'+target not in z.namelist();newparts['word/'+target]=photo
   re=E.SubElement(rels,PR+'Relationship',Id=rid,Type=R[1:-1]+'/image',Target=target);rnew.append(re)
   roman=fac.p(row['roman'],'EB Garamond',108,align='right',bidi=False,before=0,after=40,line=240,break_before=row['start_break'],keep=True)
   title=fac.p(row['title'],'خط الثلثي الصمت',52 if len(row['title'])<25 else 42,True,'center',True,120,80,280,keep=True)
   note=fac.p('الترقيم بحسب ترتيب المحتويات، لا بحسب تسمية الباب.','Amiri',20,False,'center',True,20,500,280,keep=True);note.append(curve(fac,portrait_right))
   sect=[]
   for k in row['sections']:
    p0=byid[k];t=''.join(x.text or ''for x in p0.iter(q('t'))).strip();assert t;sect.append(t)
   if row.get('combine_sections'):
    # Explicit current actual E0–8 and subsequent section النبوة, E9–13; compact list without inventing labels.
    labels=['الإلزامات من صفر إلى ثمانية','قسم النبوة','الإلزامات من تسعة إلى ثلاثة عشر']
   else:labels=sect
   sectionps=[fac.p(t,'Amiri',24 if row['roman']=='IV'else 26,False,'right',True,60,160,280)for t in labels]
   pic=fac.p('',align='center',before=0,after=0,line=240);pic.append(cloned_picture(frame,fac,'Original Kant botanical frame – '+row['name']));pic.append(cloned_picture(statue,fac,row['name'],rid))
   portraits=[pic,fac.p(row['name'],'Amiri',26,False,'center',True,80,40,260),fac.p(row['portrait_caption'],'Amiri',18,False,'center',True,0,130,260),fac.p('«'+row['quote']+'»','Amiri',24,False,'center',True,80,60,280),fac.p(row['quote_source'],'Amiri',19,False,'center',True,0,100,260),fac.p('الاقتباس تقدير لصاحبه ولا يعبر عن رأي الباب.','Amiri',18,False,'center',True,0,0,260)]
   tab=table(fac,sectionps if portrait_right else portraits,portraits if portrait_right else sectionps)
   nodes=[roman,title,note,tab]
   if row['end_break']:
    p=fac.p('',align='center',before=0,after=0,line=20);r=el(p,'r');el(r,'br',type='page');nodes.append(p)
   for node in nodes:heading.addprevious(node);inserted.append(node)
   records.append({'roman':row['roman'],'anchor':row['anchor'],'opener_anchor':roman.get(A14),'title':row['title'],'portrait_right':portrait_right,'actual_section_source_anchors':row['sections'],'actual_section_texts':sect,'displayed_sections':labels,'portrait_original_sha':aa['sha256'],'portrait_mono_sha':h(photo),'quote':row['quote'],'quote_source':row['quote_source'],'quote_url':row['quote_url'],'portrait_license_and_source':aa,'native_block_count':len(nodes),'start_break':row['start_break'],'end_break':row['end_break']})
  xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True);newrels=E.tostring(rels,encoding='UTF-8',xml_declaration=True,standalone=True)
  # Exact canonical inverse of all pre-existing native XML; original sections/IDs/fields unchanged.
  for x in inserted:body.remove(x)
  assert h(E.tostring(root,method='c14n',exclusive=True))==oldcanon
  for x in rnew:rels.remove(x)
  assert h(E.tostring(rels,method='c14n',exclusive=True))==oldrels
  with ZipFile(a.output,'w')as o:
   o.comment=z.comment
   for info in z.infolist():o.writestr(copy.copy(info),xml if info.filename==DOC else newrels if info.filename==RELS else z.read(info.filename))
   for k,v in newparts.items():o.writestr(k,v)
  with ZipFile(a.output)as o:assert o.testzip()is None and all(o.read(k)==z.read(k)for k in z.namelist()if k not in [DOC,RELS])
  rep={'source_sha':h(a.source.read_bytes()),'candidate_sha':h(a.output.read_bytes()),'existing_document_canonical_inverse':oldcanon,'existing_relationships_canonical_inverse':oldrels,'all_existing_other_zip_parts_exact':True,'new_media_parts':list(newparts),'openers':records,'title_font':'خط الثلثي الصمت (Khatt Thuluthy Samt, exact internal Arabic family; synthetic bold from actual regular font)'}
  a.output.with_suffix('.openers.json').write_text(json.dumps(rep,ensure_ascii=False,indent=1));print(json.dumps({k:v for k,v in rep.items()if k!='openers'}));print('OPENERS',[(r['roman'],r['opener_anchor'])for r in records])
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);p.add_argument('--only');a=p.parse_args();assert a.source.resolve()!=a.output.resolve()and not a.output.exists();main(a)
