#!/usr/bin/env python3
"""Resume exhaustive native layout visual audit after monolithic/sub-slice failures.
Only failed core ranges are bisected, exact top-level boundaries, no gaps. Smaller
native sub-slices use minimal preceding RunningTopic context; each successful leaf
is rasterized and counted once. Eventually isolates any reproducible single-block
renderer failure. Does not claim global pagination or official TOC field refresh."""
import argparse,json,time,concurrent.futures,threading,traceback
from pathlib import Path
from zipfile import ZipFile
from structural_audit_streaming import top_blocks,q,IDs
from slice_visual_audit import render_one,H
def main(a):
 src=a.docx.resolve();root=a.output.resolve();renderer=a.renderer.resolve();plan=json.loads(a.plan.read_text());assert plan['source_sha']==H(src)
 primary=root/'slice-visual-progress.json'
 while True:
  if primary.exists():
   p=json.loads(primary.read_text())
   if p['completed_chunks']+len(p['failed_chunks'])==p['planned_chunks']:break
  time.sleep(10)
 assert p['source_sha']==plan['source_sha']
 print('Primary pass ended; failed ranges',list(p['failed_chunks']),flush=True)
 old_success={int(k):x for k,x in p['result_by_chunk'].items()};queue=[];all_leaves=[];failed_single=[];split_records=[];lock=threading.Lock()
 # Read actual nearest RunningTopic and heading boundaries once, lightweight.
 topics=[];ids=[];boundaries=set()
 with ZipFile(src)as z:
  last=None
  for i,b in enumerate(top_blocks(z)):
   if b.tag==q('sectPr'):break
   ids.append(next(iter(IDs(b)),None))
   if b.tag==q('p'):
    pp=b.find(q('pPr'));s=pp.find(q('pStyle'))if pp is not None else None;name=s.get(q('val'))if s is not None else ''
    if name=='RunningTopic':last=i
    if name in ('RunningTopic','Heading1','Heading2','Heading3'):boundaries.add(i)
   topics.append(last)
 assert len(ids)==plan['body_core_blocks']
 def split(ch,path):
  start,end=ch['core_start'],ch['core_end_exclusive']
  if end-start<=1:return []
  mid=(start+end)//2
  near=[i for i in range(max(start+1,mid-30),min(end,mid+31))if i in boundaries]
  if near:mid=min(near,key=lambda x:abs(x-mid))
  assert start<mid<end
  new=[]
  parent=int(ch.get('parent_chunk',ch['chunk']))
  for k,(lo,hi)in enumerate([(start,mid),(mid,end)]):
   bits=path+[k];node=1
   for b in bits:node=node*2+b
   uid=parent*100000+node
   previous=topics[lo];context=previous if previous is not None and previous<lo and lo-previous<=min(60,hi-lo) else None
   render_start=context if context is not None else lo
   new.append({'chunk':uid,'parent_chunk':parent,'split_path':bits,'core_start':lo,'core_end_exclusive':hi,'render_start':render_start,'render_end_exclusive':hi,'overlap_context_blocks':lo-render_start,'actual_running_topic_context':context if context is not None else (lo if previous==lo else None),'first_id':ids[lo],'last_id':ids[hi-1]})
  split_records.append({'failed_parent':ch['chunk'],'parent_core':[start,end],'children':[[x['chunk'],x['core_start'],x['core_end_exclusive']]for x in new]})
  return new
 for k in p['failed_chunks']:
  ch=plan['chunks'][int(k)-1];assert ch['chunk']==int(k)
  parts=split(ch,[])
  if parts:queue.extend(parts)
  else:failed_single.append({'chunk':ch['chunk'],'core':[ch['core_start'],ch['core_end_exclusive']],'anchor':ids[ch['core_start']],'error':p['failed_chunks'][k]})
 progress=root/'slice-visual-retry-progress.json'
 def checkpoint():
  covered=sorted([x['core']for x in old_success.values()]+[x['core']for x in all_leaves])
  # successful core intervals never overlap; gaps remain only pending/failed.
  assert all(a[1]<=b[0]for a,b in zip(covered,covered[1:]))
  gaps=[];last=0
  for lo,hi in covered:
   if lo>last:gaps.append([last,lo])
   last=hi
  if last<plan['body_core_blocks']:gaps.append([last,plan['body_core_blocks']])
  report={'source_sha':plan['source_sha'],'initial_completed_chunks':len(old_success),'initial_failed_chunks':p['failed_chunks'],'retry_successful_leaves':len(all_leaves),'retry_single_block_failures':failed_single,'bisections':split_records,'successful_core_ranges':covered,'completed_core_blocks':sum(hi-lo for lo,hi in covered),'planned_core_blocks':plan['body_core_blocks'],'uncovered_core_ranges':gaps,'all_core_layout_covered':not gaps,'successful_retry_reports':all_leaves,'global_pagination_not_verified':True,'global_TOC_PAGEREF_hold':True}
  progress.write_text(json.dumps(report,ensure_ascii=False,indent=1));return report
 checkpoint()
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers)as pool:
  running={}
  while queue or running:
   while queue and len(running)<a.workers:
    ch=queue.pop(0);running[pool.submit(render_one,src,ch,root,renderer,a)]=ch
   done,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
   for f in done:
    ch=running.pop(f)
    try:x=f.result();all_leaves.append({k:v for k,v in x.items()if k!='page_inventory'})
    except Exception as e:
     print('Retry failed',ch['chunk'],ch['core_start'],ch['core_end_exclusive'],str(e),flush=True)
     children=split(ch,ch['split_path'])
     if children:queue.extend(children)
     else:failed_single.append({'chunk':ch['chunk'],'core':[ch['core_start'],ch['core_end_exclusive']],'anchor':ids[ch['core_start']],'error':str(e)})
    checkpoint()
 result=checkpoint();print(json.dumps({k:v for k,v in result.items()if k not in ['successful_retry_reports','successful_core_ranges','bisections']},ensure_ascii=False),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('docx',type=Path);p.add_argument('plan',type=Path);p.add_argument('output',type=Path);p.add_argument('--renderer',type=Path,default=Path('restored-root/renderer'));p.add_argument('--workers',type=int,default=2);p.add_argument('--timeout',type=int,default=900);main(p.parse_args())
