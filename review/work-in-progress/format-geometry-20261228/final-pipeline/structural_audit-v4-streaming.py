#!/usr/bin/env python3
"""Independent loss audit for a formatted, add-only DOCX. Does not alter source or final.
Existing document semantic token stream (including all unanchored paragraphs),
math, fields, IDs, note refs, hyperlinks, bookmarks, media and relationships must survive.
Only documented new chapter openers and sayalan diagram are excluded from inverse."""
import argparse,hashlib,json,posixpath,re,collections,itertools
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A14='{http://schemas.microsoft.com/office/word/2010/wordml}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';P='{http://schemas.openxmlformats.org/package/2006/relationships}';WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}';V='{urn:schemas-microsoft-com:vml}'
q=lambda t:W+t
H=lambda b:hashlib.sha256(b).hexdigest()
local=lambda t:t.rsplit('}',1)[-1]
def txt(p):return ''.join(e.text or '' for e in p.iter(q('t')))
def part_names(z):return [n for n in z.namelist() if re.fullmatch(r'word/(document|footnotes|endnotes|header[^/]*|footer[^/]*|comments[^/]*)\.xml',n)]
def parse(z,n):return E.fromstring(z.read(n))
def counts(x):return dict(collections.Counter(x))
def dups(x):return {k:v for k,v in counts(x).items()if v>1}
def noteids(root,kind):return [x.get(q('id')) for x in root.iter(q(kind))]
def IDs(root):return [x.get(A14+'paraId')for x in root.iter(q('p'))if x.get(A14+'paraId')]
def filter_added(root,original):
 body=root.find(q('body'));new=[]
 if body is None:return new
 for ch in list(body):
  ids=IDs(ch)
  if ids and not any(i in original for i in ids):
   if all(i.startswith('7EFE')or i in {'7EF10001','7EF10002','7EF10003'}for i in ids):
    new.append({'ids':ids,'type':local(ch.tag),'text':txt(ch)[:120]});body.remove(ch)
 return new
def events(root):
 # All native semantic nodes, ordered, including unanchored paragraph structures.
 # Ignore presentation-only geometry and extra native arrows within existing blank connector cells.
 keep={'t','instrText','delText','delInstrText','fldChar','fldSimple','footnoteReference','endnoteReference','footnoteRef','endnoteRef','footnote','endnote','bookmarkStart','bookmarkEnd','commentRangeStart','commentRangeEnd','commentReference','hyperlink','br','cr','tab','sym','object','numPr','numId','ilvl','vMerge','hMerge','p','tbl','tr','tc','sectPr'}
 for x in root.iter():
  if not isinstance(x.tag,str):continue
  k=local(x.tag)
  if x.tag==q('tab')and x.getparent().tag==q('tabs'):continue
  if x.tag.startswith(M) or (x.tag.startswith(W) and k in keep):
   if k in ['p','tbl','tr','tc','sectPr']:at={j:v for j,v in x.attrib.items()if j in [A14+'paraId',A14+'textId']} if k=='p' else {}
   else:at=x.attrib
   yield (x.tag,tuple(sorted(at.items())),x.text if k in ['t','instrText','delText','delInstrText']or x.tag.startswith(M) else '')
def records(xs):return H(repr(list(xs)).encode())
def relations(z):
 results={};dangling=[];ids_dups={}
 for n in z.namelist():
  if not n.endswith('.rels'):continue
  rr=parse(z,n);rels=rr.findall(P+'Relationship');du=dups(x.get('Id')for x in rels)
  if du:ids_dups[n]=du
  map={}
  prefix=posixpath.dirname(posixpath.dirname(n)) if '/_rels/' in n else ''
  if n=='_rels/.rels':prefix=''
  for e in rels:
   id=e.get('Id');target=e.get('Target');mode=e.get('TargetMode');map[id]=(target,e.get('Type'),mode)
   if mode!='External':
    t=posixpath.normpath(posixpath.join(prefix,target.lstrip('/'))) if not target.startswith('/') else target.lstrip('/')
    if t not in z.namelist():dangling.append([n,id,target,t])
  results[n]=map
 return results,dangling,ids_dups
def layout(root):
 pp=[]
 for x in root.iter(q('sectPr')):
  pp.append({k:dict(el.attrib) for k in ['pgSz','pgMar','pgNumType','type','cols','docGrid','titlePg'] if (el:=x.find(q(k)))is not None})
 return pp
def code_counts(root):
 return counts(' '.join((x.text or '').split())for x in root.iter(q('instrText')))
def style_info(z):
 r=parse(z,'word/styles.xml')
 out={}
 for name in ['Normal','Heading3','FootnoteText']:
  p=next((s for s in r.iter(q('style')) if s.get(q('styleId'))==name),None)
  if p is None:continue
  out[name]={local(x.tag):{local(a):b for a,b in x.attrib.items()}for pp in [p.find(q('pPr')),p.find(q('rPr'))]if pp is not None for x in pp}
 return out
def new_ids(before,after):return {k:v for k,v in after.items()if v>before.get(k,0)}
def rail_edges(root):
 # Logical edge presence only (color/weight formatting can change). Native blank
 # connector tables intentionally replace old line borders with editable arrows;
 # all other proof paragraph and table-cell rails must retain exact edge topology.
 def sig(b):
  return tuple(sorted(local(x.tag) for x in b if x.get(q('val'))not in ('nil','none'))) if b is not None else ()
 ps=[(p.get(A14+'paraId'),sig(p.find(q('pPr')+'/'+q('pBdr'))))for p in root.iter(q('p'))]
 cells=[]
 for t in root.iter(q('tbl')):
  cap=t.find(q('tblPr')+'/'+q('tblCaption'));name=cap.get(q('val'),'')if cap is not None else ''
  if 'DivisionConnector' in name and not txt(t).strip() and not IDs(t):continue
  for tr in t.findall(q('tr')):
   cells.append(tuple(sig(tc.find(q('tcPr')+'/'+q('tcBorders')))for tc in tr.findall(q('tc'))))
 return ps,cells
def main(a):
 report={'source':str(a.source),'final':str(a.final),'source_sha':H(a.source.read_bytes()),'final_sha':H(a.final.read_bytes()),'parts':{},'errors':[]}
 err=report['errors'];ids0=[];ids1=[];docpr0=[];docpr1=[]
 with ZipFile(a.source)as z,ZipFile(a.final)as f,ZipFile(a.reference)as ref:
  if f.testzip():err.append('CRC failure')
  origset=set(z.namelist());finalset=set(f.namelist())
  if origset-finalset:err.append(['missing ZIP parts',sorted(origset-finalset)])
  # Existing binary media/content exact. Font assets can be appended, never overwritten.
  binary_mismatch=[n for n in origset&finalset if not(n.endswith('.xml')or n.endswith('.rels'))and z.read(n)!=f.read(n)]
  if binary_mismatch:err.append(['changed binary parts',binary_mismatch])
  report['new_zip_parts']=sorted(finalset-origset)
  for n in part_names(z):
   sr=parse(z,n);fr=parse(f,n);sids=IDs(sr);fids=IDs(fr);ids0.extend(sids);ids1.extend(fids)
   docpr0.extend((n,e.get('id'))for e in sr.iter(WP+'docPr'));docpr1.extend((n,e.get('id'))for e in fr.iter(WP+'docPr'))
   p={'original_paragraphs':sum(1 for _ in sr.iter(q('p'))),'final_paragraphs':sum(1 for _ in fr.iter(q('p'))),'original_ids':len(sids),'final_ids':len(fids),'original_field_codes':code_counts(sr),'final_field_codes':code_counts(fr)}
   if n=='word/document.xml':
    p['section_layout_before']=layout(sr);p['section_layout_after']=layout(fr)
    p['added_blocks']=filter_added(fr,set(sids))
    p['removed_only_authorized_added_blocks']=len(p['added_blocks'])
    # Existing embedded drawing and object relationship IDs + native IDs remain.
    olddr=[(e.get('id'),e.get('name')) for e in sr.iter(WP+'docPr')]
    newdr=[(e.get('id'),e.get('name')) for e in fr.iter(WP+'docPr')]
    missing_draw=list((collections.Counter(olddr)-collections.Counter(newdr)).elements())
    p['missing_original_drawing_IDs']=missing_draw
    if missing_draw:err.append(['lost original drawing IDs',missing_draw])
    for key in ['embed','link','id']:
     oldrr=collections.Counter(x.get(R+key)for x in sr.iter() if x.get(R+key));newrr=collections.Counter(x.get(R+key)for x in fr.iter() if x.get(R+key))
     if oldrr-newrr:err.append(['lost original drawing/section/hyperlink relationships',key,dict(oldrr-newrr)])
    p['page_count_not_inferred_from_XML']=True
   if n=='word/document.xml':
    ps0,cs0=rail_edges(sr);ps1,cs1=rail_edges(fr)
    p['logical_paragraph_border_edges_equal']=ps0==ps1;p['logical_cell_border_edges_equal']=cs0==cs1
    p['logical_paragraph_border_count']=sum(bool(x[1])for x in ps0);p['cell_rows_audited']=len(cs0)
    if ps0!=ps1:err.append(['logical paragraph rail changed',n])
    if cs0!=cs1:err.append(['logical cell rail changed outside exempt blank connectors',n])
   # Incremental event comparison avoids materializing million-token lists.
   h0=hashlib.sha256();h1=hashlib.sha256();cnt0=0;cnt1=0;missing=object();same=True
   for i,(x,y) in enumerate(itertools.zip_longest(events(sr),events(fr),fillvalue=missing)):
    if x is not missing:h0.update(repr(x).encode());h0.update(b'\x00');cnt0+=1
    if y is not missing:h1.update(repr(y).encode());h1.update(b'\x00');cnt1+=1
    if x!=y:
     same=False
     if 'first_mismatch'not in p:p['first_mismatch']=[i,repr(x)[:450],repr(y)[:450]]
   p['semantic_source_hash']=h0.hexdigest();p['semantic_final_inverse_hash']=h1.hexdigest();p['semantic_equal']=same;p['source_semantic_events']=cnt0;p['final_semantic_events']=cnt1
   if not same:err.append(['semantic changed',n,p.get('first_mismatch'),cnt0,cnt1])
   for k in ['footnote','endnote','footnoteReference','endnoteReference','bookmarkStart','bookmarkEnd']:
    # Capture counts of note and bookmark IDs before/after.
    p[k+'_count']=len(noteids(fr,k))
    if k in ['footnote','endnote']:
     p[k+'_duplicate_before']=dups(noteids(sr,k));p[k+'_duplicate_after']=dups(noteids(fr,k))
     if p[k+'_duplicate_after']:err.append(['duplicate notes',n,k,p[k+'_duplicate_after']])
   report['parts'][n]=p
  report['paraID_duplicates_before']=dups(ids0);report['paraID_duplicates_after']=dups(ids1)
  if new_ids(report['paraID_duplicates_before'],report['paraID_duplicates_after']):err.append(['new paraID duplicates',new_ids(report['paraID_duplicates_before'],report['paraID_duplicates_after'])])
  d0=dups(docpr0);d1=dups(docpr1);report['drawing_docPr_duplicates_before']={str(k):v for k,v in d0.items()};report['drawing_docPr_duplicates_after']={str(k):v for k,v in d1.items()}
  if new_ids(d0,d1):err.append(['new docPr duplicates',{str(k):v for k,v in new_ids(d0,d1).items()}])
  old_rel,od,oid=relations(z);new_rel,nd,nid=relations(f)
  report['relationship_dangling_before']=od;report['relationship_dangling_after']=nd;report['relationship_duplicate_before']=oid;report['relationship_duplicate_after']=nid
  if [x for x in nd if x not in od]:err.append(['new dangling relationships',[x for x in nd if x not in od]])
  if nid:err.append(['relationship ID duplicates',nid])
  changes=[]
  for n,m in old_rel.items():
   for id,v in m.items():
    if new_rel.get(n,{}).get(id)!=v:changes.append([n,id,v,new_rel.get(n,{}).get(id)])
  if changes:err.append(['changed original relationships',changes])
  dr=parse(f,'word/document.xml');foot=parse(f,'word/footnotes.xml')if 'word/footnotes.xml'in finalset else None
  if foot is not None:
   refs=noteids(dr,'footnoteReference');notes=noteids(foot,'footnote')
   report['footnotes']={'references':len(refs),'notes':len(notes),'missing':sorted(set(refs)-set(notes)),'orphan_nonnegative':sorted(x for x in set(notes)-set(refs) if int(x)>0)}
   if report['footnotes']['missing']:err.append(['missing footnote targets',report['footnotes']['missing']])
  report['reference_sections']=layout(parse(ref,'word/document.xml'))
  report['styles_final']=style_info(f);report['styles_reference']=style_info(ref)
  st=report['styles_final']
  for name,face in [('Normal','Amiri'),('FootnoteText','Amiri'),('Heading3','Reem Kufi')]:
   fonts=st.get(name,{}).get('rFonts',{})
   if any(fonts.get(k)!=face for k in ('ascii','hAnsi','cs','eastAsia')):err.append(['incorrect style font',name,fonts])
  for name in ['Normal','FootnoteText']:
   for k in ['b','bCs']:
    if st[name].get(k,{}).get('val','1')!='0':err.append(['unexpected bold style',name,k])
  report['contents_titles']=[]
  for p in dr.iter(q('p')):
   if txt(p).strip()=='المحتويات':
    pp=p.find(q('pPr'));run=[]
    for rr in p.iter(q('r')):
     if not txt(rr):continue
     rp=rr.find(q('rPr'));run.append({'text':txt(rr),'b':(rp.find(q('b')).get(q('val'),'1')if rp is not None and rp.find(q('b'))is not None else None),'bCs':(rp.find(q('bCs')).get(q('val'),'1')if rp is not None and rp.find(q('bCs'))is not None else None)})
    report['contents_titles'].append({'id':p.get(A14+'paraId'),'runs':run})
  # Geometry inventory and native diagram names. Top-level main-body table tolerance
  # excludes deliberate rail margins and page-spanning special cover designs.
  widths=[];rows_over=[];rows_under=[];tables=0;max_width=0
  for t in dr.iter(q('tbl')):
   tables+=1;g=t.find(q('tblGrid'))
   if g is None:continue
   gs=[int(c.get(q('w'),'0'))for c in g.findall(q('gridCol'))];max_width=max(max_width,sum(gs))
   if t.getparent().tag==q('body') and sum(gs)>7766 and t.find(q('tblPr')+'/'+q('tblW'))is not None:
    widths.append({'first_id':next(iter(IDs(t)),None),'sum':sum(gs)})
   for tr in t.findall(q('tr')):
    span=0
    for tc in tr.findall(q('tc')):
     p=tc.find(q('tcPr'));gsp=p.find(q('gridSpan'))if p is not None else None;span+=int(gsp.get(q('val'),'1'))if gsp is not None else 1
    if span>len(gs):rows_over.append([next(iter(IDs(t)),None),span,len(gs)])
    if span<len(gs):rows_under.append([next(iter(IDs(t)),None),span,len(gs)])
  report['geometry']={'tables':tables,'top_level_over_body_7766':widths,'row_spans_over_grid':rows_over,'row_spans_under_grid':rows_under,'max_grid_width':max_width,'VML_groups':[{k:e.get(k)for k in ('id','style','coordsize')}for e in dr.iter(V+'group')],'drawing_count':sum(1 for _ in dr.iter(q('drawing'))),'wrap_modes':counts(local(x.tag)for e in dr.iter(WP+'anchor')for x in e if local(x.tag).startswith('wrap'))}
  # Effective direct prose checks; titles, proof tables, diagrams, field and note roles excluded.
  prose_faces=collections.Counter();prose_bold=collections.Counter();suspect=[]
  for p in dr.find(q('body')).findall(q('p')):
   s=txt(p).strip();pp=p.find(q('pPr'));style=pp.find(q('pStyle'))if pp is not None else None
   if len(s)<65 or not re.search('[\u0600-\u06ff]',s) or (style is not None and style.get(q('val'))!='Normal') or any(True for _ in p.iter(q('drawing')))or any(True for _ in p.iter(q('pict')))or any(True for _ in p.iter(q('fldChar'))):continue
   for r in p.iter(q('r')):
    t=txt(r);rp=r.find(q('rPr'))
    if not re.search('[\u0600-\u06ff]',t):continue
    rf=rp.find(q('rFonts'))if rp is not None else None;face=(rf.get(q('cs'))if rf is not None else None)or 'Normal→Amiri'
    bcs=rp.find(q('bCs'))if rp is not None else None
    b=(bcs.get(q('val'),'1')if bcs is not None else 'inherit-regular')
    prose_faces[face]+=1;prose_bold[b]+=1
    if (face not in ['Amiri','Normal→Amiri']or b not in ['0','inherit-regular','false']) and len(suspect)<100:suspect.append({'id':p.get(A14+'paraId'),'face':face,'boldCS':b,'sample':s[:110]})
  report['direct_prose_format']={'face_counts':dict(prose_faces),'bold_counts':dict(prose_bold),'first_suspects':suspect}
  # Native font relationship resolution, embed target and editable permissions validated by font scripts.
  ft=parse(f,'word/fontTable.xml');report['embedded_fonts']=[{'face':e.get(q('name')),'embeds':[{'role':local(x.tag),'rid':x.get(R+'id'),'key':x.get(q('fontKey'))} for x in e if local(x.tag).startswith('embed')]}for e in ft.iter(q('font')) if any(local(x.tag).startswith('embed')for x in e)]
  if not any(x['face']=='خط الثلثي الصمت' for x in report['embedded_fonts']):err.append('missing actual chapter title font')
 report['structural_gate_pass']=not err
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2))
 print(json.dumps({'structural_gate_pass':not err,'errors':err,'parts':len(report['parts']),'original_paraIDs':len(ids0),'final_paraIDs':len(ids1),'new_zip_parts':len(report['new_zip_parts']),'footnotes':report.get('footnotes'), 'geometry':{k:v for k,v in report['geometry'].items() if k not in ['VML_groups','top_level_over_body_7766','row_spans_over_grid','row_spans_under_grid']},'report':str(a.report)},ensure_ascii=False))
 return 0 if not err else 1
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('final',type=Path);p.add_argument('reference',type=Path);p.add_argument('report',type=Path);raise SystemExit(main(p.parse_args()))
