#!/usr/bin/env python3
"""Independent exact W53–55 native rail scope audit between source and formatted
candidate. Scope anchored by actual W53 heading 5E994307 and W56 7D380001.
Logical paragraph edges, cell rails/spans, every native semantic event, IDs and
native proof paragraph order preserved; physical twip widths may change."""
import argparse,json,hashlib
from pathlib import Path
from zipfile import ZipFile
from structural_audit_streaming import top_blocks,q,IDs,txt,digest,events,rail_edges
def inspect(f):
 out=[];active=False;headings=[]
 with ZipFile(f)as z:
  for b in top_blocks(z):
   ids=IDs(b)
   if '5E994307'in ids:assert txt(b).strip()=='الوصل ٥٣';active=True
   if '7D380001'in ids and active:assert txt(b).strip()=='الوصل ٥٦';break
   if not active:continue
   if any(i in ids for i in ['5E994307','5D3C0B84','1E5A92E4']):headings.append((ids[0],txt(b).strip()))
   ps,cs=rail_edges(b);spans=[];table_ids=[]
   for t in b.iter(q('tbl')):
    cap=t.find(q('tblPr')+'/'+q('tblCaption'));name=cap.get(q('val'),'')if cap is not None else ''
    if 'DivisionConnector'in name and not txt(t).strip()and not IDs(t):continue
    table_ids.append((name,next(iter(IDs(t)),None)))
    for tr in t.findall(q('tr')):
     row=[]
     for tc in tr.findall(q('tc')):
      pr=tc.find(q('tcPr'));span=pr.find(q('gridSpan'))if pr is not None else None;row.append(int(span.get(q('val'),'1'))if span is not None else 1)
     spans.append(row)
   out.append({'ids':ids,'native_semantic':digest(events(b)),'paragraph_rails':ps,'cell_rails':cs,'proof_table_row_spans':spans,'proof_table_names':table_ids})
 assert len(headings)==3 and active
 return out,headings
def main(a):
 x,h=inspect(a.source);y,hh=inspect(a.target);assert h==hh
 diff=[{'index':i,'source_ids':u['ids'],'target_ids':v['ids']}for i,(u,v)in enumerate(zip(x,y))if u!=v]
 outer={'451F73A3','02F4DBCE','411233EF','530907D5','607FD1CD','4AAD0AAE','44F40B8C','59FCF9F8','36461D43'}
 expected_tables={'W53FitchScope_408F2DF0','W54FitchScope_4E33A42F','W55FitchScope_77382C7B'}
 sx={i:v for o in x for i,v in o['paragraph_rails']if i in outer};sy={i:v for o in y for i,v in o['paragraph_rails']if i in outer}
 tx={n for o in x for n,_ in o['proof_table_names']};ty={n for o in y for n,_ in o['proof_table_names']}
 outer_ok=set(sx)==outer==set(sy)and all(not v for v in sx.values())and all(not v for v in sy.values())
 tables_ok=expected_tables<=tx and expected_tables<=ty
 ok=len(x)==len(y)and not diff and outer_ok and tables_ok
 r={'source_sha':hashlib.sha256(a.source.read_bytes()).hexdigest(),'target_sha':hashlib.sha256(a.target.read_bytes()).hexdigest(),'scope_headings':h,'source_blocks':len(x),'target_blocks':len(y),'native_semantic_events':sum(o['native_semantic'][1]for o in x),'native_paraIDs':sum(len(o['ids'])for o in x),'paragraph_rails':sum(sum(bool(v)for _,v in o['paragraph_rails'])for o in x),'proof_cell_rail_rows':sum(len(o['cell_rails'])for o in x),'proof_tables':[t for o in x for t in o['proof_table_names']],'guard_corrected_outer_pBdr_absent':outer_ok,'guard_corrected_continuous_tables_present':tables_ok,'all_semantic_and_rail_span_equal':ok,'diff':diff}
 a.report.write_text(json.dumps(r,ensure_ascii=False,indent=2));print(json.dumps(r,ensure_ascii=False));return 0 if ok else 1
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('target',type=Path);p.add_argument('report',type=Path);raise SystemExit(main(p.parse_args()))
