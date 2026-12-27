"""Reversible local native-Word patch: paragraph replacements, contiguous geometry, exact insertions."""
import argparse,json,re,base64,hashlib,copy
from zipfile import ZipFile
from pathlib import Path
from lxml import etree as E
H=lambda b:hashlib.sha256(b).hexdigest()
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}'
def spans(raw,ids):
 found={}
 for hit in re.finditer(rb'<w:p(?=[\s>])[^>]*w14:paraId="([0-9A-Fa-f]{8})"[^>]*>',raw):
  i=hit.group(1).decode().upper()
  if i not in ids:continue
  assert i not in found;end=raw.find(b'</w:p>',hit.end());assert end>=0 and re.search(rb'<w:p(?=[\s>])',raw[hit.end():end]) is None;found[i]=(hit.start(),end+6)
 assert set(found)==ids,(set(found),ids);return found
def ids_in(raw):return [x.decode().upper() for x in re.findall(rb'w14:paraId="([0-9A-Fa-f]{8})"',raw)]
def apply(raw,patch,regions,insertions,footnote_append,reverse=False):
 ids={r['paraId'] for r in patch}|{r[k] for r in regions for k in ('first','last')}|{r[k] for r in insertions for k in ('anchor','following')}
 for r in regions:
  if r.get('allowed_moved_ids'): ids.update([r['reverse_first'],r['reverse_last']])
 loc=spans(raw,ids);changes=[]
 for r in patch:
  a,b=loc[r['paraId']];old=base64.b64decode(r['old_raw_xml_b64']);new=base64.b64decode(r['new_raw_xml_b64']);assert H(old)==r['old_raw_xml_sha256'] and H(new)==r['new_raw_xml_sha256']
  if reverse:old,new=new,old
  assert raw[a:b]==old;changes.append((a,b,new))
 for r in regions:
  old=base64.b64decode(r['old']);new=base64.b64decode(r['new']);assert H(old)==r['old_sha256'] and H(new)==r['new_sha256'];assert ids_in(old)==r['old_ids'] and ids_in(new)==r['new_ids']
  original_order=[i for i in r['new_ids'] if i in r['old_ids']]
  if r.get('allowed_moved_ids'):
   moved=set(r['allowed_moved_ids']);assert len(moved)==len(r['allowed_moved_ids'])
   assert r['part']=='word/document.xml' and not r.get('start_after') and not r.get('end_before') and not r.get('between_anchors')
   assert len(set(r['old_ids']))==len(r['old_ids']) and len(set(r['new_ids']))==len(r['new_ids'])
   assert set(original_order)==set(r['old_ids']) and moved<=set(r['old_ids'])
   assert original_order==r['new_original_order']
   assert [i for i in original_order if i not in moved]==[i for i in r['old_ids'] if i not in moved]
   assert r['first']==r['old_ids'][0] and r['last']==r['old_ids'][-1]
   assert r['reverse_first']==r['new_ids'][0] and r['reverse_last']==r['new_ids'][-1]
   assert r['reverse_first'] in r['old_ids'] and r['reverse_last'] in r['old_ids']
   assert r.get('reorder_justification') and r.get('native_original_raw_sha256') and r.get('native_after_raw_sha256')
   for region_raw,shas in ((old,r['native_original_raw_sha256']),(new,r['native_after_raw_sha256'])):
    assert set(shas)==set(r['old_ids'])
    for k,(x,y) in spans(region_raw,set(shas)).items(): assert H(region_raw[x:y])==shas[k]
   first=r['reverse_first'] if reverse else r['first'];last=r['reverse_last'] if reverse else r['last']
   a,b=loc[first][0],loc[last][1]
  else:
   assert original_order==r['old_ids']
   a=loc[r['first']][1] if r.get('start_after',r.get('between_anchors',False)) else loc[r['first']][0];b=loc[r['last']][0] if r.get('end_before',r.get('between_anchors',False)) else loc[r['last']][1]

  if reverse:old,new=new,old
  assert raw[a:b]==old;changes.append((a,b,new))
 for r in insertions:
  a=loc[r['anchor']][1];b=loc[r['following']][0];payload=base64.b64decode(r['payload']);assert H(payload)==r['sha256'] and ids_in(payload)==r['new_ids'];assert H(raw[slice(*loc[r['anchor']])])==r.get('anchor_after_sha256' if reverse else 'anchor_before_sha256',r.get('anchor_sha256')) and H(raw[slice(*loc[r['following']])])==r.get('following_after_sha256' if reverse else 'following_before_sha256',r.get('following_sha256'))
  if reverse:assert raw[a:b]==payload;changes.append((a,b,b''))
  else:assert a==b;changes.append((a,b,payload))
 for r in footnote_append:
  payload=base64.b64decode(r['payload']);assert H(payload)==r['sha256'] and ids_in(payload)==r['new_ids'];end=raw.rfind(b'</w:footnotes>');assert end>=0
  if reverse:
   a=end-len(payload);assert raw[a:end]==payload;changes.append((a,end,b''))
  else:changes.append((end,end,payload))
 out=[];pos=0
 for st,en,b in sorted(changes):assert st>=pos;out.extend((raw[pos:st],b));pos=en
 out.append(raw[pos:]);result=b''.join(out);E.fromstring(result);return result
def main():
 ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('patch',type=Path);ap.add_argument('output',type=Path);ap.add_argument('report',type=Path);a=ap.parse_args();assert a.source.resolve()!=a.output.resolve()
 p=json.loads(a.patch.read_text());assert H(a.source.read_bytes())==p['input_sha256'];text_rows=p['rows'];geometry_rows=p.get('geometry_rows',[]);rows=text_rows+geometry_rows;regions=p.get('regions',[]);insertions=p.get('insertions',[]);footnote_append=p.get('footnote_append',[]);parts={r['part'] for r in rows+regions+insertions+footnote_append};assert parts<={'word/document.xml','word/footnotes.xml'}
 # Geometry-only paragraphs must lose only a verified pPr border; never count them as text revisions.
 for gr in geometry_rows:
  old=base64.b64decode(gr['old_raw_xml_b64']);new=base64.b64decode(gr['new_raw_xml_b64'])
  assert re.sub(rb'<w:pBdr>.*?</w:pBdr>',b'',old,flags=re.S)==new and old!=new
 out={};newids=[i for r in regions for i in r['new_ids'] if i not in r['old_ids']]+[i for r in insertions+footnote_append for i in r['new_ids']];assert len(newids)==len(set(newids))
 with ZipFile(a.source) as z:
  existing=set()
  for n in z.namelist():
   if n.startswith('word/') and n.endswith('.xml'):existing.update(ids_in(z.read(n)))
  assert not existing&set(newids),'new native ID collision'
  for part in parts:
   raw=z.read(part);gs=[[r for r in group if r['part']==part] for group in (rows,regions,insertions,footnote_append)];out[part]=apply(raw,*gs);assert apply(out[part],*gs,True)==raw
  reordered=[r for r in regions if r.get('allowed_moved_ids')]
  if reordered:
   import collections
   olddoc=E.fromstring(z.read('word/document.xml'));newdoc=E.fromstring(out['word/document.xml'])
   def refmap(root):
    return collections.Counter((p.get(P+'paraId'),f.get(W+'id')) for p in root.iter(W+'p') for f in p.iter(W+'footnoteReference'))
   assert not footnote_append and refmap(olddoc)==refmap(newdoc),'native note reference changed during reorder'
  if footnote_append:
   notes=[str(n) for r in footnote_append for n in r['new_note_ids']];assert len(notes)==len(set(notes))
   oldnotes=E.fromstring(z.read('word/footnotes.xml'));newnotes=E.fromstring(out['word/footnotes.xml']);doc=E.fromstring(out.get('word/document.xml',z.read('word/document.xml')))
   for n in notes:
    assert not any(f.get(W+'id')==n for f in oldnotes.iter(W+'footnote'))
    assert sum(f.get(W+'id')==n for f in newnotes.iter(W+'footnote'))==1
    assert sum(f.get(W+'id')==n for f in doc.iter(W+'footnoteReference'))==1
  with ZipFile(a.output,'w') as c:
   c.comment=z.comment
   for f in z.infolist():c.writestr(copy.copy(f),out.get(f.filename,z.read(f)))
  with ZipFile(a.output) as c:assert c.testzip() is None and c.namelist()==z.namelist() and all(c.read(n)==z.read(n) for n in z.namelist() if n not in parts)
 output=H(a.output.read_bytes());assert not p.get('output_sha256') or output==p['output_sha256']
 metrics=dict(status='verified_work_branch_candidate_not_main',input_sha256=p['input_sha256'],output_sha256=output,count=len(text_rows)+sum(len(r['old_ids'])+len(r.get('new_text_ids',[])) for r in regions)+sum(len(r['new_ids']) for r in insertions+footnote_append),replacements=len(text_rows),geometry_only_paragraphs=len(geometry_rows),geometry_repairs_total=len(p.get('geometry_history',[])),region_original_paragraphs=sum(len(r['old_ids']) for r in regions),inserted_text=sum(len(r['new_ids']) for r in insertions)+sum(len(r.get('new_text_ids',[])) for r in regions),inserted_footnotes=sum(len(r['new_ids']) for r in footnote_append),new_structural_ids=[i for r in regions for i in r['new_ids'] if i not in r['old_ids'] and i not in r.get('new_text_ids',[])],parts=sorted(parts),identical_outside_splices=True,inverse_restores_exact_original_xml=True)
 a.report.write_text(json.dumps(metrics,indent=1));print(metrics)
if __name__=='__main__':main()
