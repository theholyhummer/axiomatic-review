"""Create a reversible rendering-only copy with document-order numeric footnote links.
All native paraId and text stay exact. Do not apply to authoritative source absent owner authorization.
"""
from pathlib import Path
from zipfile import ZipFile
import re,copy,json,hashlib,argparse
H=lambda b:hashlib.sha256(b).hexdigest()
REF=re.compile(rb'(<w:footnoteReference\b[^>]*?\bw:id=")(-?\d+)(")')
NOTE=re.compile(rb'<w:footnote(?=[\s>])[^>]*\bw:id="(-?\d+)"[^>]*>')
def split_notes(raw):
 records=[];pos=0
 for m in NOTE.finditer(raw):
  end=raw.find(b'</w:footnote>',m.end())+len(b'</w:footnote>');assert end>m.end();records.append(dict(id=m.group(1).decode(),start=m.start(),end=end,raw=raw[m.start():end]))
 assert records and all(a['end']==b['start'] for a,b in zip(records,records[1:]));return records
def note_tag(raw,old,new):
 m=NOTE.match(raw);assert m and m.group(1).decode()==old
 a,b=m.span(1);return raw[:a]+new.encode()+raw[b:]
def normalize(d,f):
 refs=[x.group(2).decode() for x in REF.finditer(d)];assert len(refs)==len(set(refs));rs=split_notes(f);positive={r['id']:r for r in rs if int(r['id'])>0};assert set(refs)==set(positive)
 mapping={old:str(i+1) for i,old in enumerate(refs)};inv={v:k for k,v in mapping.items()};d2=REF.sub(lambda x:x.group(1)+mapping[x.group(2).decode()].encode()+x.group(3),d)
 prefix=f[:rs[0]['start']];suffix=f[rs[-1]['end']:];special=[r for r in rs if int(r['id'])<=0];assert rs[:len(special)]==special
 f2=prefix+b''.join(r['raw'] for r in special)+b''.join(note_tag(positive[i]['raw'],i,mapping[i]) for i in refs)+suffix
 # Verify exact reversal by replacing numeric IDs and restoring only old note order.
 backd=REF.sub(lambda x:x.group(1)+inv[x.group(2).decode()].encode()+x.group(3),d2);assert backd==d
 rs2=split_notes(f2);by_new={r['id']:r for r in rs2 if int(r['id'])>0};backf=prefix+b''.join(r['raw'] for r in special)+b''.join(note_tag(by_new[mapping[r['id']]]['raw'],mapping[r['id']],r['id']) for r in rs if int(r['id'])>0)+suffix;assert backf==f
 return d2,f2,dict(order_before=[r['id'] for r in rs],reference_order_before=refs,old_to_new=mapping,doc_before_sha256=H(d),doc_after_sha256=H(d2),footnotes_before_sha256=H(f),footnotes_after_sha256=H(f2),reverse_exact=True,all_note_bodies_except_link_id_unchanged=True)
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('output',type=Path);ap.add_argument('report',type=Path);a=ap.parse_args()
 with ZipFile(a.source) as z:
  d,f,r=normalize(z.read('word/document.xml'),z.read('word/footnotes.xml'))
  with ZipFile(a.output,'w') as o:
   o.comment=z.comment
   for n in z.infolist():o.writestr(copy.copy(n),d if n.filename=='word/document.xml' else f if n.filename=='word/footnotes.xml' else z.read(n.filename))
  with ZipFile(a.output) as o:assert o.testzip() is None and all(o.read(n)==z.read(n) for n in z.namelist() if n not in ['word/document.xml','word/footnotes.xml'])
 r.update(status='rendering_copy_only_pending_owner_authorization',source_sha256=H(a.source.read_bytes()),output_sha256=H(a.output.read_bytes()));a.report.write_text(json.dumps(r,indent=1));print('normalized refs',len(r['old_to_new']),'reverse exact',r['reverse_exact'])
