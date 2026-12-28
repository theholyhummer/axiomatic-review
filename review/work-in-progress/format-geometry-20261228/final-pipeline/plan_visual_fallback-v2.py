#!/usr/bin/env python3
"""Plan exhaustive native block-layout slices if monolithic Writer PDF exhausts resources.
Does not claim global pagination/TOC verification. Every original top-level block is
covered once in core ranges; optional overlap supplies preceding running-topic context.
Uses render_excerpt.py for isolated actual DOCX subtrees/section geometry."""
import argparse,json,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from structural_audit_streaming import top_blocks,q,IDs,txt
def main(a):
 entries=[];topic=None;sections=[]
 with ZipFile(a.docx)as z:
  for index,b in enumerate(top_blocks(z)):
   style=None
   if b.tag==q('p'):
    pp=b.find(q('pPr'));st=pp.find(q('pStyle'))if pp is not None else None;style=st.get(q('val'))if st is not None else None
    if style=='RunningTopic':topic=index
   if b.tag==q('sectPr'):break
   if any(True for _ in b.iter(q('sectPr'))):sections.append(index+1)
   entries.append({'idx':index,'first_id':next(iter(IDs(b)),None),'kind':E.QName(b).localname,'style':style,'topic':topic})
 ends=[];start=0;n=len(entries)
 while start<n:
  desired=min(n,start+a.max_blocks);inside=[i for i in sections if start<i<=desired]
  if inside:end=max(inside)
  elif desired==n:end=n
  else:
   low=max(start+1,desired-200);candidates=[k for k in range(low,desired+1)if entries[k].get('style')in ['RunningTopic','Heading1','Heading2','Heading3']]
   end=max(candidates)if candidates else desired
  assert end>start
  previous=entries[start].get('topic');render_start=start
  if previous is not None and previous<start and start-previous<=180:render_start=previous
  ends.append({'chunk':len(ends)+1,'core_start':start,'core_end_exclusive':end,'render_start':render_start,'render_end_exclusive':end,'first_id':entries[start]['first_id'],'last_id':entries[end-1]['first_id'],'overlap_context_blocks':start-render_start,'actual_running_topic_context':previous if previous is not None and render_start<=previous<=start else None,'starts_after_section_boundary':start in [0]+sections,'command':f'python restored-root/renderer/render_excerpt.py {a.docx} CHUNK-{len(ends)+1:03} --start {render_start} --end {end}'})
  start=end
 assert sum(x['core_end_exclusive']-x['core_start']for x in ends)==n
 rep={'source_sha':hashlib.sha256(a.docx.read_bytes()).hexdigest(),'body_core_blocks':n,'all_covered_exactly_once':True,'chunks':ends,'limitation':'Slice-local pagination and STYLEREF context cannot replace full monolithic document global page numbering or TOC refresh.'}
 a.report.write_text(json.dumps(rep,ensure_ascii=False,indent=2));print('Planned',len(ends),'native core chunks for',n,'blocks; no rendering executed.')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('docx',type=Path);p.add_argument('report',type=Path);p.add_argument('--max-blocks',type=int,default=1200);main(p.parse_args())
