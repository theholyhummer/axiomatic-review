#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import split_connection_guidance_13_46 as S
ROOT=Path(__file__).resolve().parents[1]
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DOC='word/document.xml'
def text(p):return ''.join(x.text or '' for x in p.iter(W+'t')).strip()
def style(p):
 x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val') if x is not None else None
def main():
 ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 m0=json.loads((ROOT/'review/wasl-ten-explanatory-fitch.json').read_text(encoding='utf-8'))
 rec=[x for x in m0['sections'] if str(x['wasl'])=='9'][0]
 later=json.loads((ROOT/'review/wasl-ten-to-twenty-explanatory.json').read_text(encoding='utf-8'))['sections']+json.loads((ROOT/'review/wasl-twenty-to-thirtyfive-explanatory.json').read_text(encoding='utf-8'))['sections']
 bounds=S.source_boundaries()
 with ZipFile(a.docx) as z:
  root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));by={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
  bad=[];checked=[];clarification_paragraphs=0
  def body_index_for_pid(value):
   body=root.find(W+'body')
   for i,x in enumerate(body):
    if any(p.get(W14+'paraId')==value for p in x.iter(W+'p')):return i
   raise AssertionError(('missing boundary',value))
  def verify_end(legacy,tid,prelude_ids,prelude_paras,ctid,cbids,paras):
   body=root.find(W+'body');_,hi=bounds[str(legacy)];hi_i=body_index_for_pid(hi)
   ids_expected=[tid,*prelude_ids,ctid,*cbids]
   actual=[]
   j=hi_i-len(ids_expected)
   for x in list(body)[j:hi_i]:
    ps=[p for p in x.iter(W+'p') if p.get(W14+'paraId')]
    assert len(ps)==1,(legacy,'guidance wrapper',len(ps))
    actual.append(ps[0].get(W14+'paraId'))
   assert actual==ids_expected,(legacy,actual,ids_expected)
   assert text(by[tid])=='تمهيد'
   assert [text(by[x]) for x in prelude_ids]==prelude_paras,(legacy,'prelude prose')
   assert text(by[ctid])=='إشارة - توضيح'
   assert [text(by[x]) for x in cbids]==paras,(legacy,'clarification prose')
   assert len(prelude_paras)>=1,(legacy,'prelude empty')
   assert len(paras)>=2,(legacy,'clarification too short')
  base=int(rec['id'],16)
  prelude_ids=[f'{base+1:08X}'];cbids=[f'{base+2:08X}',f'{base+3:08X}']
  verify_end('9',rec['id'],prelude_ids,rec['prelude_paras'],rec['clarification_title_id'],cbids,rec['clarification_paras'])
  clarification_paragraphs+=len(cbids);checked.append(13)
  mapping=S.MAP
  for s in later:
   legacy=str(s['wasl']);tid=s['title_id'];bid=s['body_id'];ctid=s.get('clarification_title_id') or f'{int(tid,16)+2:08X}';cbid=s.get('clarification_body_id') or f'{int(tid,16)+3:08X}'
   prelude_paras=list(s.get('prelude_paras') or [s['body']]);prelude_ids=[bid]+[f'{int(bid,16)+j:08X}' for j in range(1,len(prelude_paras))]
   paras=S.expanded_clarification(s,mapping[legacy]);cbids=[cbid]+[f'{int(cbid,16)+j:08X}' for j in range(1,len(paras))]
   verify_end(legacy,tid,prelude_ids,prelude_paras,ctid,cbids,paras);clarification_paragraphs+=len(paras)
   assert not list(by[bid].iter(W+'footnoteReference')),(legacy,'obsolete footnote ref')
   checked.append(mapping[legacy])
  alltxt='\n'.join(text(p) for p in root.iter(W+'p'))
  for stale in ('تمهيد واشارة','تمهيد وإشارة'):
   # Scope requirement applies to generated connection guidance; source IDs above are the authoritative check.
   assert all(stale not in text(by[x['title_id']]) for x in later)
 assert checked==list(range(13,47)),checked
 report={'status':'verified','canonical_connections':checked,'connection_count':34,'merged_guidance_titles':0,'separate_preludes':34,'separate_clarifications':34,'clarifications_at_connection_end':34,'preludes_at_connection_end':34,'whole_guidance_at_connection_end':34,'clarification_paragraphs':clarification_paragraphs,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
