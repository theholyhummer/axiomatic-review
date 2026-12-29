#!/usr/bin/env python3
"""Low-memory full structural audit of huge DOCX via exact top-level body subtree streaming.
Compares every original native semantic event and logical proof rail, all paraIDs incl
unanchored blocks, equations, refs, fields, note IDs, existing binary parts/relationship targets.
Only the explicitly authorized new chapter opener and W30 diagram blocks are excluded.
Passes independently of stage-by-stage inverse checks without loading the whole document DOM."""
import argparse,collections,itertools,hashlib,json,posixpath,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import structural_audit as base
from structural_audit import W,A14,M,R,P,WP,V,q,H,local,txt,IDs,events,rail_edges,relations,style_info,layout,code_counts,dups,new_ids,part_names
DOC='word/document.xml'
def digest(items):
 h=hashlib.sha256();n=0
 for v in items:h.update(repr(v).encode('utf-8'));h.update(b'\x00');n+=1
 return h.hexdigest(),n
def collect_ids(z,n):
 ids=[]
 with z.open(n)as fp:
  for _,p in E.iterparse(fp,events=('end',),tag=q('p')):
   if p.get(A14+'paraId'):ids.append(p.get(A14+'paraId'))
   p.clear()
   while p.getprevious() is not None:del p.getparent()[0]
 return ids
def top_blocks(z,n=DOC):
 with z.open(n)as fp:
  for _,e in E.iterparse(fp,events=('end',)):
   parent=e.getparent()
   if parent is not None and parent.tag==q('body'):
    yield e
    e.clear()
    while e.getprevious() is not None:del parent[0]
def binary_equal(z,w,n):
 if z.getinfo(n).file_size!=w.getinfo(n).file_size:return False
 with z.open(n)as a,w.open(n)as b:
  while True:
   x=a.read(1024*1024);y=b.read(1024*1024)
   if x!=y:return False
   if not x:return True
def state():
 return {'ids':[],'docPr':collections.Counter(),'rel_attrs':collections.Counter(),'footnote_refs':collections.Counter(),'endnote_refs':collections.Counter(),'bookmark_starts':collections.Counter(),'bookmark_ends':collections.Counter(),'field_codes':collections.Counter(),'sections':[],'added_blocks':[],'all_blocks':0,'old_blocks':0,'semantic_events':0,'logical_rail_paragraphs':0,'rail_rows':0,'tables':0,'max_grid_width':0,'overwide_tables':[],'rows_over':[],'rows_under':[],'VML_groups':[],'wraps':collections.Counter(),'prose_faces':collections.Counter(),'prose_bold':collections.Counter(),'contents_title':[]}
def add_inventory(block,st):
 st['all_blocks']+=1;ids=IDs(block);st['ids'].extend(ids)
 st['docPr'].update((e.get('id'),e.get('name'))for e in block.iter(WP+'docPr'))
 for k in ['embed','link','id']:st['rel_attrs'].update((k,x.get(R+k))for x in block.iter()if x.get(R+k))
 st['footnote_refs'].update(e.get(q('id'))for e in block.iter(q('footnoteReference')))
 st['endnote_refs'].update(e.get(q('id'))for e in block.iter(q('endnoteReference')))
 st['bookmark_starts'].update(e.get(q('id'))for e in block.iter(q('bookmarkStart')))
 st['bookmark_ends'].update(e.get(q('id'))for e in block.iter(q('bookmarkEnd')))
 st['field_codes'].update(' '.join((e.text or '').split())for e in block.iter(q('instrText')))
 st['sections'].extend(layout(block))
 for t in block.iter(q('tbl')):
  st['tables']+=1;g=t.find(q('tblGrid'))
  if g is None:continue
  gs=[int(x.get(q('w'),'0'))for x in g.findall(q('gridCol'))];st['max_grid_width']=max(st['max_grid_width'],sum(gs))
  if t is block and sum(gs)>7766:st['overwide_tables'].append([ids[0]if ids else None,sum(gs)])
  for tr in t.findall(q('tr')):
   span=0
   for tc in tr.findall(q('tc')):
    pp=tc.find(q('tcPr'));sp=pp.find(q('gridSpan'))if pp is not None else None;span+=int(sp.get(q('val'),'1'))if sp is not None else 1
   if span!=len(gs):st['rows_over'if span>len(gs)else'rows_under'].append([ids[0]if ids else None,span,len(gs)])
 st['VML_groups'].extend({k:e.get(k)for k in ['id','style','coordsize']}for e in block.iter(V+'group'))
 st['wraps'].update(local(x.tag)for e in block.iter(WP+'anchor')for x in e if local(x.tag).startswith('wrap'))
 if block.tag==q('p'):
  s=txt(block).strip();pp=block.find(q('pPr'));sty=pp.find(q('pStyle'))if pp is not None else None
  if s=='المحتويات':
   for r in block.iter(q('r')):
    if not txt(r):continue
    rp=r.find(q('rPr'));st['contents_title'].append({'id':block.get(A14+'paraId'),'text':txt(r),'bold':rp.find(q('b')).get(q('val'),'1')if rp is not None and rp.find(q('b'))is not None else None,'boldCs':rp.find(q('bCs')).get(q('val'),'1')if rp is not None and rp.find(q('bCs'))is not None else None})
  if len(s)>=65 and re.search('[\u0600-\u06ff]',s)and (sty is None or sty.get(q('val'))=='Normal') and not any(True for _ in block.iter(q('drawing')))and not any(True for _ in block.iter(q('pict')))and not any(True for _ in block.iter(q('fldChar'))):
   for rr in block.iter(q('r')):
    if not re.search('[\u0600-\u06ff]',txt(rr)):continue
    rp=rr.find(q('rPr'));rf=rp.find(q('rFonts'))if rp is not None else None;bc=rp.find(q('bCs'))if rp is not None else None
    st['prose_faces'][(rf.get(q('cs'))if rf is not None else None)or 'Normal→Amiri']+=1;st['prose_bold'][bc.get(q('val'),'1')if bc is not None else 'inherit-regular']+=1
 return ids
def summaries(z,st,source_ids=None,note_inverse=None):
 for block in top_blocks(z):
  if note_inverse is not None:
   for e in block.iter(q('footnoteReference')):
    i=e.get(q('id'));assert i in note_inverse;e.set(q('id'),note_inverse[i])
  ids=add_inventory(block,st)
  if source_ids is not None and ids and not any(i in source_ids for i in ids):
   if all(i.startswith('7EFE')or i in {'7EF10001','7EF10002','7EF10003'}for i in ids):
    st['added_blocks'].append({'ids':ids,'kind':local(block.tag),'text':txt(block)[:100]});continue
  sem,n=digest(events(block));ps,cs=rail_edges(block);st['old_blocks']+=1;st['semantic_events']+=n;st['logical_rail_paragraphs']+=sum(bool(x[1])for x in ps);st['rail_rows']+=len(cs)
  yield {'id':ids[0]if ids else None,'kind':local(block.tag),'semantic':sem,'events':n,'paragraph_edges':digest(ps)[0],'cell_rails':digest(cs)[0]}
def serial(st):
 out={}
 for k,v in st.items():
  if isinstance(v,collections.Counter):
   out[k]={str(x):n for x,n in v.items()}
  elif k=='ids':out['paraIDs']=len(v);out['duplicate_paraIDs']=dups(v)
  else:out[k]=v
 return out
def main(a):
 err=[];rep={'source_sha':H(a.source.read_bytes()),'final_sha':H(a.final.read_bytes()),'parts':{},'errors':err};note_inverse=None
 if a.footnote_id_map:
  nm=json.loads(a.footnote_id_map.read_text());assert nm['normal_refs_and_records']==561 and nm['all_original_body_bytes_exact_after_numeric_inverse'] and nm['all_original_note_bytes_exact_after_numeric_inverse']
  note_inverse={str(x['new_numeric_id']):str(x['original_numeric_id']) for x in nm['mapping']};assert len(note_inverse)==561 and len(set(note_inverse.values()))==561
  rep['authorized_footnote_numeric_bijection']={'report_sha':H(a.footnote_id_map.read_bytes()),'normal_refs':561,'original_note_children_exact':nm['all_note_text_and_paraIDs_native_children_exact'],'actual_numeric_ids_1_to_561':True}
 with ZipFile(a.source)as z,ZipFile(a.final)as w,ZipFile(a.reference)as rf:
  assert w.testzip()is None
  orig_ids=set(collect_ids(z,DOC));s0=state();s1=state();h0=hashlib.sha256();h1=hashlib.sha256();sentinel=object();diffs=[]
  for i,(x,y)in enumerate(itertools.zip_longest(summaries(z,s0),summaries(w,s1,orig_ids,note_inverse),fillvalue=sentinel)):
   if x is not sentinel:h0.update(repr(x).encode())
   if y is not sentinel:h1.update(repr(y).encode())
   if x!=y and len(diffs)<30:diffs.append({'index':i,'source':str(x),'final':str(y)})
   if (i+1)%5000==0:print('Body blocks audited',i+1,flush=True)
  if diffs:err.append(['body block semantic/rail mismatch',diffs])
  rep['parts'][DOC]={'source_block_hash':h0.hexdigest(),'final_inverse_block_hash':h1.hexdigest(),'differences':diffs,'source':serial(s0),'final':serial(s1)}
  for k in ['footnote_refs','endnote_refs','bookmark_starts','bookmark_ends','field_codes']:
   # New authorized add-only openers/figure have no references/bookmarks/fields.
   if s0[k]!=s1[k]:err.append(['body reference/field/notes mismatch',k,str(s0[k]-s1[k])[:300],str(s1[k]-s0[k])[:300]])
  if s0['docPr']-s1['docPr']:err.append(['missing existing native drawing IDs',str(s0['docPr']-s1['docPr'])])
  d0=collections.Counter();d1=collections.Counter()
  for (k,n),v in s0['docPr'].items():d0[k]+=v
  for (k,n),v in s1['docPr'].items():d1[k]+=v
  rep['docPr_duplicates_before']={k:v for k,v in d0.items()if v>1};rep['docPr_duplicates_after']={k:v for k,v in d1.items()if v>1}
  if new_ids(rep['docPr_duplicates_before'],rep['docPr_duplicates_after']):err.append(['new docPr drawing ID collision',rep['docPr_duplicates_after']])
  if s0['rel_attrs']-s1['rel_attrs']:err.append(['missing existing body relationships',str(s0['rel_attrs']-s1['rel_attrs'])])
  all0=list(s0['ids']);all1=list(s1['ids']);note_sets={}
  for n in part_names(z):
   if n==DOC:continue
   x=base.parse(z,n);y=base.parse(w,n);
   if note_inverse is not None and n=='word/footnotes.xml':
    actual=[e.get(q('id'))for e in y.iter(q('footnote')) if int(e.get(q('id')))>0];assert len(actual)==561 and set(actual)==set(note_inverse)
    for e in y.iter(q('footnote')):
     i=e.get(q('id'))
     if i not in ('-1','0'):e.set(q('id'),note_inverse[i])
   i0=IDs(x);i1=IDs(y);all0+=i0;all1+=i1
   hash0,c0=digest(events(x));hash1,c1=digest(events(y))
   p={'source_semantic_sha':hash0,'final_semantic_sha':hash1,'source_events':c0,'final_events':c1,'equal':(hash0,c0)==(hash1,c1)}
   if not p['equal']:err.append(['native content mismatch',n])
   for k in ['footnote','endnote']:
    notes=base.noteids(y,k)
    if notes:note_sets[k]=notes;p[k+'s']=len(notes);p[k+'_duplicates']=dups(notes)
    if dups(notes):err.append(['duplicate notes',n,k])
   rep['parts'][n]=p
  dup0=dups(all0);dup1=dups(all1);rep['paraID_duplicates_before']=dup0;rep['paraID_duplicates_after']=dup1
  if new_ids(dup0,dup1):err.append(['new paragraph ID collision',new_ids(dup0,dup1)])
  for k in ['footnote','endnote']:
   refs=s1[k+'_refs'];notes=note_sets.get(k,[])
   missing=sorted(set(refs)-set(notes));orph=sorted(x for x in set(notes)-set(refs)if int(x)>0)
   rep[k+'s']={'references':sum(refs.values()),'notes':len(notes),'missing':missing,'orphan_nonnegative':orph}
   if missing:err.append(['missing notes',k,missing])
  oldset=set(z.namelist());newset=set(w.namelist());rep['new_parts']=sorted(newset-oldset)
  if oldset-newset:err.append(['missing package parts',sorted(oldset-newset)])
  old_rel,od,oid=relations(z);new_rel,nd,nid=relations(w)
  rep['dangling_rel_before']=od;rep['dangling_rel_after']=nd
  if [x for x in nd if x not in od]or nid:err.append(['new dangling/duplicate relationships',nd,nid])
  for n,rels in old_rel.items():
   for k,v in rels.items():
    if new_rel.get(n,{}).get(k)!=v:err.append(['changed original relationship',n,k])
  bad=[n for n in oldset&newset if not n.endswith(('.xml','.rels'))and not binary_equal(z,w,n)]
  if bad:err.append(['binary original loss',bad])
  rep['styles_final']=style_info(w);rep['styles_reference']=style_info(rf)
  # Match effective owner-requested exceptions.
  for name,face in [('Normal','Amiri'),('FootnoteText','Amiri'),('Heading3','Reem Kufi')]:
   s=rep['styles_final'].get(name,{});fonts=s.get('rFonts',{})
   if any(fonts.get(k)!=face for k in ['ascii','hAnsi','cs','eastAsia']):err.append(['font mismatch',name,fonts])
  for name in ['Normal','FootnoteText']:
   if any(rep['styles_final'][name].get(k,{}).get('val','1')!='0'for k in ['b','bCs']):err.append(['bold mismatch',name])
  ft=base.parse(w,'word/fontTable.xml')
  rep['embedded_fonts']=[{'face':x.get(q('name')),'roles':[local(e.tag)for e in x if local(e.tag).startswith('embed')]}for x in ft.iter(q('font'))if any(local(e.tag).startswith('embed')for e in x)]
  fdict={x['face']:x['roles']for x in rep['embedded_fonts']}
  if not {'embedRegular','embedBold'}<=set(fdict.get('Reem Kufi',[]))or not fdict.get('خط الثلثي الصمت'):err.append(['missing font embedding',fdict])
  if s1['overwide_tables'] or s1['rows_over'] or s1['rows_under']:err.append(['table width/grid discrepancy',s1['overwide_tables'][:20],s1['rows_over'][:20],s1['rows_under'][:20]])
 rep['structural_gate_pass']=not err;rep['original_global_paraIDs']=len(all0);rep['final_global_paraIDs']=len(all1)
 a.report.write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps({'structural_gate_pass':not err,'errors':err,'body_blocks':s0['old_blocks'],'semantic_events':s0['semantic_events'],'logical_pBdr_count':s0['logical_rail_paragraphs'],'cell_rail_rows':s0['rail_rows'],'paraIDs':[len(all0),len(all1)],'footnotes':rep.get('footnotes'),'tables':s1['tables'],'report':str(a.report)},ensure_ascii=False));return 0 if not err else 1
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('final',type=Path);p.add_argument('reference',type=Path);p.add_argument('report',type=Path);p.add_argument('--footnote-id-map',type=Path);raise SystemExit(main(p.parse_args()))
