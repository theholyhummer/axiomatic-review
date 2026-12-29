#!/usr/bin/env python3
"""Word compatibility: exact bijection of normal footnote numeric IDs by body encounter.
Keep all native note record XML order, actual text, paragraph IDs, note mark/hyperlinks,
all other document bytes and other package parts. Special separator IDs remain -1,0.
Reversal maps every reference and record to its original ID; inverse byte exact."""
import re,hashlib,json,copy,sys,collections
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';H=lambda b:hashlib.sha256(b).hexdigest()
source,out=map(Path,sys.argv[1:3]);assert not out.exists()
# Exact known native namespace prefix. Match only the targeted element attribute, never arbitrary text IDs.
PREF=re.compile(rb'(<w:footnoteReference\b[^>]*?\bw:id=")(-?\d+)("[^>]*>)')
PNOTE=re.compile(rb'(<w:footnote\b[^>]*?\bw:id=")(-?\d+)("[^>]*>)')
def get_ids(p,b):return [int(m.group(2))for m in p.finditer(b)]
def transform(p,b,mapping):
 hits=[]
 def sub(m):
  k=int(m.group(2));new=mapping.get(k,k);hits.append((k,new));return m.group(1)+str(new).encode()+m.group(3)
 return p.sub(sub,b),hits
def note_records(b):
 r=E.fromstring(b);out=[]
 for n in r:
  assert n.tag==W+'footnote';i=int(n.get(W+'id'));pids=[p.get(A)for p in n.iter(W+'p')];texts=[x.text or''for x in n.iter(W+'t')];marks=sum(1 for _ in n.iter(W+'footnoteRef'));q=copy.deepcopy(n);del q.attrib[W+'id'];out.append((i,pids,texts,marks,H(E.tostring(q,method='c14n',exclusive=True))))
 return out
with ZipFile(source)as z:
 doc=z.read('word/document.xml');foot=z.read('word/footnotes.xml');refs=get_ids(PREF,doc);nids=get_ids(PNOTE,foot)
 assert len(refs)==561 and len(set(refs))==561 and len(nids)==563 and len(set(nids))==563 and set(refs)==set(nids)-{-1,0}
 assert nids[:2]==[-1,0] and all(i>0 for i in refs)
 mapping={old:i for i,old in enumerate(refs,1)};inverse={new:old for old,new in mapping.items()};assert len(mapping)==len(inverse)==561
 n0=note_records(foot);assert [x[0]for x in n0]==nids and all(x[3]==1 for x in n0[2:])
 doc1,dh=transform(PREF,doc,mapping);foot1,fh=transform(PNOTE,foot,mapping)
 assert get_ids(PREF,doc1)==list(range(1,562)) and get_ids(PNOTE,foot1)==[-1,0]+[mapping[i]for i in nids[2:]]
 assert transform(PREF,doc1,inverse)[0]==doc and transform(PNOTE,foot1,inverse)[0]==foot
 n1=note_records(foot1);assert [(mapping.get(x[0],x[0]),*x[1:])for x in n0]==n1
 metadata=[]
 for part in z.namelist():
  if not part.endswith('.xml')or part in ('word/document.xml','word/footnotes.xml'):continue
  b=z.read(part);a=get_ids(PREF,b);n=get_ids(PNOTE,b)
  # Header/footer/other story references are not expected; only special footnote declarations allowed.
  assert not a,(part,a)
  assert all(k in (-1,0)for k in n),(part,n)
  if n:metadata.append({'part':part,'special_numeric_ids':n})
 with ZipFile(out,'w')as w:
  w.comment=z.comment
  for info in z.infolist():w.writestr(copy.copy(info),doc1 if info.filename=='word/document.xml'else foot1 if info.filename=='word/footnotes.xml'else z.read(info.filename))
 with ZipFile(out)as w:
  assert all(w.read(n)==z.read(n)for n in z.namelist()if n not in ('word/document.xml','word/footnotes.xml'))
 byid={x[0]:x for x in n0};rows=[{'original_numeric_id':i,'new_numeric_id':mapping[i],'original_physical_note_index':nids.index(i),'original_paraIDs':byid[i][1],'note_text_unicode_sha256':H(''.join(byid[i][2]).encode()),'note_text_unicode_chars':len(''.join(byid[i][2])),'exact_native_note_children_c14n_sha256':byid[i][4]}for i in refs]
rep={'source_sha':H(source.read_bytes()),'candidate_sha':H(out.read_bytes()),'normal_refs_and_records':561,'old_numeric_max':max(refs),'new_numeric_max':561,'new_body_ids_chronological_1_to_561':True,'original_note_record_order_exact':True,'all_note_text_and_paraIDs_native_children_exact':True,'all_original_body_bytes_exact_after_numeric_inverse':True,'all_original_note_bytes_exact_after_numeric_inverse':True,'all_other_zip_parts_exact':True,'special_metadata_unchanged':metadata,'mapping':rows};out.with_suffix('.footnote-id-map.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps({k:v for k,v in rep.items()if k!='mapping'},ensure_ascii=False))
