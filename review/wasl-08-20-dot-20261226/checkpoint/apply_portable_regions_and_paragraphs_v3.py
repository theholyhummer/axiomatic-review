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
def apply(raw,patch,regions,insertions,reverse=False):
 ids={r['paraId'] for r in patch}|{r[k] for r in regions for k in ('first','last')}|{r[k] for r in insertions for k in ('anchor','following')}
 loc=spans(raw,ids);changes=[]
 for r in patch:
  a,b=loc[r['paraId']];old=base64.b64decode(r['old_raw_xml_b64']);new=base64.b64decode(r['new_raw_xml_b64']);assert H(old)==r['old_raw_xml_sha256'] and H(new)==r['new_raw_xml_sha256']
  if reverse:old,new=new,old
  assert raw[a:b]==old;changes.append((a,b,new))
 for r in regions:
  a=loc[r['first']][1] if r.get('between_anchors') else loc[r['first']][0];b=loc[r['last']][0] if r.get('between_anchors') else loc[r['last']][1];old=base64.b64decode(r['old']);new=base64.b64decode(r['new']);assert H(old)==r['old_sha256'] and H(new)==r['new_sha256'];assert ids_in(old)==r['old_ids'] and ids_in(new)==r['new_ids'];assert [i for i in r['new_ids'] if i in r['old_ids']]==r['old_ids']
  if reverse:old,new=new,old
  assert raw[a:b]==old;changes.append((a,b,new))
 for r in insertions:
  a=loc[r['anchor']][1];b=loc[r['following']][0];payload=base64.b64decode(r['payload']);assert H(payload)==r['sha256'] and ids_in(payload)==r['new_ids'];assert H(raw[slice(*loc[r['anchor']])])==r['anchor_sha256'] and H(raw[slice(*loc[r['following']])])==r['following_sha256']
  if reverse:assert raw[a:b]==payload;changes.append((a,b,b''))
  else:assert a==b;changes.append((a,b,payload))
 out=[];pos=0
 for st,en,b in sorted(changes):assert st>=pos;out.extend((raw[pos:st],b));pos=en
 out.append(raw[pos:]);result=b''.join(out);E.fromstring(result);return result
def main():
 ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('patch',type=Path);ap.add_argument('output',type=Path);ap.add_argument('report',type=Path);a=ap.parse_args();assert a.source.resolve()!=a.output.resolve()
 p=json.loads(a.patch.read_text());assert H(a.source.read_bytes())==p['input_sha256'];rows=p['rows'];regions=p.get('regions',[]);insertions=p.get('insertions',[]);parts={r['part'] for r in rows+regions+insertions};assert parts<={'word/document.xml','word/footnotes.xml'}
 out={};newids=[i for r in regions for i in r['new_ids'] if i not in r['old_ids']]+[i for r in insertions for i in r['new_ids']];assert len(newids)==len(set(newids))
 with ZipFile(a.source) as z:
  existing=set()
  for n in z.namelist():
   if n.startswith('word/') and n.endswith('.xml'):existing.update(ids_in(z.read(n)))
  assert not existing&set(newids),'new native ID collision'
  for part in parts:
   raw=z.read(part);gs=[[r for r in group if r['part']==part] for group in (rows,regions,insertions)];out[part]=apply(raw,*gs);assert apply(out[part],*gs,True)==raw
  with ZipFile(a.output,'w') as c:
   c.comment=z.comment
   for f in z.infolist():c.writestr(copy.copy(f),out.get(f.filename,z.read(f)))
  with ZipFile(a.output) as c:assert c.testzip() is None and c.namelist()==z.namelist() and all(c.read(n)==z.read(n) for n in z.namelist() if n not in parts)
 output=H(a.output.read_bytes());assert not p.get('output_sha256') or output==p['output_sha256']
 metrics=dict(status='verified_work_branch_candidate_not_main',input_sha256=p['input_sha256'],output_sha256=output,count=len(rows)+sum(len(r['old_ids']) for r in regions)+sum(len(r['new_ids']) for r in insertions),replacements=len(rows),region_original_paragraphs=sum(len(r['old_ids']) for r in regions),inserted_text=sum(len(r['new_ids']) for r in insertions),new_structural_ids=[i for r in regions for i in r['new_ids'] if i not in r['old_ids']],parts=sorted(parts),identical_outside_splices=True,inverse_restores_exact_original_xml=True)
 a.report.write_text(json.dumps(metrics,indent=1));print(metrics)
if __name__=='__main__':main()
