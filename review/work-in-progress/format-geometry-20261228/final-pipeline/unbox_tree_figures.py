#!/usr/bin/env python3
"""Remove visible box strokes only from three actual branching native VML figures.
Preserve native arrows, labels, coordinates, white background, all text/paraIDs.
Flowcharts q4/q5 and segmented q7 triangle retain their meaningful geometry."""
import argparse,hashlib,json,re,copy
from pathlib import Path
from zipfile import ZipFile
H=lambda x:hashlib.sha256(x).hexdigest()
GROUPS={
 'Figure_q7-flow':['q7-flowroot','q7-flowded','q7-flowcomplete','q7-flowincomplete','q7-flowactual','q7-flowuni','q7-flowcounter','q7-flowgeneral'],
 'Figure_q10':['q10common','q10true','q10false','q10criterion'],
 'Figure_w32':['w32hyle','w32specific','w32relation','w32remaining','w32condition','w32appearing','w32actuality','w32agent']}
def main(a):
 with ZipFile(a.src)as z:
  raw=z.read('word/document.xml');out=bytearray(raw);records=[]
  # All exact node IDs, with original immediate native group boundaries.
  changed=[]
  for gid,ids in GROUPS.items():
   start=re.search(rb'<v:group\b[^>]*\bid="'+gid.encode()+rb'"[^>]*>',raw);assert start,gid
   end=raw.find(b'</v:group>',start.end());assert end>start.end()
   for id in ids:
    hits=list(re.finditer(rb'<v:rect\b[^>]*\bid="'+id.encode()+rb'"[^>]*>',raw));assert len(hits)==1,id
    m=hits[0];assert start.end()<=m.start()<end
    token=m.group();assert token.count(b'stroked="t"')==1 and b'filled="t"'in token
    ix=m.start()+token.index(b'stroked="t"')+len(b'stroked="');assert raw[ix:ix+1]==b't';out[ix:ix+1]=b'f';changed.append(ix);records.append({'figure':gid,'native_node':id,'only_attribute':'stroked:t→f'})
  # Exact byte inverse, not merely semantic equivalence.
  inverse=bytearray(out)
  for i in changed:inverse[i:i+1]=b't'
  assert inverse==raw and len(out)==len(raw)
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),bytes(out)if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  rep={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'native_nodes_unboxed':len(records),'records':records,'exact_document_byte_inverse':H(raw),'other_zip_parts_exact':True};a.out.with_suffix('.unbox.json').write_text(json.dumps(rep,indent=2));print(json.dumps(rep))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('out',type=Path);a=p.parse_args();assert not a.out.exists();main(a)
