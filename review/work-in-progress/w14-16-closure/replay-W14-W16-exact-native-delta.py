#!/usr/bin/env python3
"""Exact raw scoped native W14–16 forward/inverse preserving all other ZIP parts."""
import argparse,hashlib,tarfile,json,copy,re
from pathlib import Path
from zipfile import ZipFile
DOC='word/document.xml';FN='word/footnotes.xml';SHA=lambda x:hashlib.sha256(x).hexdigest()
def at(x,k):
 m=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>',x))
 assert len(m)==1,(k,len(m))
 return m[0].start()
def main():
 p=argparse.ArgumentParser();p.add_argument('--archive',type=Path,required=True);p.add_argument('--source',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--inverse',action='store_true');a=p.parse_args()
 assert a.source!=a.output
 assert SHA(a.archive.read_bytes())=='fd037b134a37e57684176a5dd7a6bd8ba6e6c237e24a025ae2a9aab841b41a46'
 with tarfile.open(a.archive)as t:
  M=json.load(t.extractfile('manifest.json'));old=t.extractfile('before-scope.xml').read();new=t.extractfile('after-scope.xml').read();notes=t.extractfile('append-seven-notes.xml').read()
 assert SHA(old)==M['before_scope_sha'] and SHA(new)==M['after_scope_sha'] and SHA(notes)==M['append_notes_sha']
 expected_in=M['candidate_sha'if a.inverse else 'source_sha'];expected_out=M['source_sha'if a.inverse else 'candidate_sha']
 assert SHA(a.source.read_bytes())==expected_in
 with ZipFile(a.source)as z:
  x=z.read(DOC);f=z.read(FN);lo,hi=[at(x,M[k])for k in ('scope_start','scope_end_exclusive')]
  assert SHA(x[:lo])==M['source_outside_prefix_sha'] and SHA(x[hi:])==M['source_outside_suffix_sha']
  assert x[lo:hi]==(new if a.inverse else old)
  y=x[:lo]+(old if a.inverse else new)+x[hi:]
  close=b'</w:footnotes>';assert f.count(close)==1
  if a.inverse:assert f.count(notes+close)==1;g=f.replace(notes+close,close,1)
  else:assert notes not in f;g=f.replace(close,notes+close,1)
  assert SHA(y)==M['source_document_xml_sha'if a.inverse else 'candidate_document_xml_sha']
  assert SHA(g)==M['source_footnote_xml_sha'if a.inverse else 'candidate_footnote_xml_sha']
  with ZipFile(a.output,'w')as o:
   o.comment=z.comment
   for i in z.infolist():o.writestr(copy.copy(i),y if i.filename==DOC else g if i.filename==FN else z.read(i.filename))
  with ZipFile(a.output)as o:assert o.testzip()is None and all(o.read(k)==z.read(k)for k in z.namelist()if k not in {DOC,FN})
 assert SHA(a.output.read_bytes())==expected_out;print(expected_out)
if __name__=='__main__':main()
