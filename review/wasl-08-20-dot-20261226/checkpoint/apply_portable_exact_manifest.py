"""Reproduce a scoped candidate from raw paragraph replacements only, on exact guarded latest Word."""
import argparse,json,re,base64,hashlib,copy
from zipfile import ZipFile
from pathlib import Path
from lxml import etree as E
H=lambda b:hashlib.sha256(b).hexdigest();W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
def spans(raw,ids):
 found={}
 for hit in re.finditer(rb'<w:p(?=[\s>])[^>]*w14:paraId="([0-9A-Fa-f]{8})"[^>]*>',raw):
  i=hit.group(1).decode().upper()
  if i not in ids:continue
  assert i not in found;end=raw.find(b'</w:p>',hit.end());assert end>=0 and re.search(rb'<w:p(?=[\s>])',raw[hit.end():end]) is None;found[i]=(hit.start(),end+6)
 assert set(found)==ids
 return found
def apply(raw,patch,reverse=False):
 ids={r['paraId'] for r in patch};assert len(ids)==len(patch);loc=spans(raw,ids);changes=[]
 for r in patch:
  a,b=loc[r['paraId']];old=base64.b64decode(r['old_raw_xml_b64']);new=base64.b64decode(r['new_raw_xml_b64']);assert H(old)==r['old_raw_xml_sha256'] and H(new)==r['new_raw_xml_sha256']
  if reverse:old,new=new,old
  assert raw[a:b]==old;changes.append((a,b,new))
 out=[];pos=0
 for st,en,b in sorted(changes):assert st>=pos;out.extend((raw[pos:st],b));pos=en
 out.append(raw[pos:]);return b''.join(out)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('patch',type=Path);ap.add_argument('output',type=Path);ap.add_argument('report',type=Path);a=ap.parse_args();assert a.source.resolve()!=a.output.resolve()
 p=json.loads(a.patch.read_text());assert H(a.source.read_bytes())==p['input_sha256'];assert p['restores_original_xml_byte_for_byte'];rows=p['rows'];parts={r['part'] for r in rows};assert parts<= {'word/document.xml','word/footnotes.xml'};out={}
 with ZipFile(a.source) as z:
  for part in parts:
   raw=z.read(part);patch=[r for r in rows if r['part']==part];out[part]=apply(raw,patch);assert apply(out[part],patch,True)==raw;E.fromstring(out[part])
  with ZipFile(a.output,'w') as c:
   c.comment=z.comment
   for f in z.infolist():c.writestr(copy.copy(f),out.get(f.filename,z.read(f)))
  with ZipFile(a.output) as c:assert c.testzip() is None and c.namelist()==z.namelist() and all(c.read(n)==z.read(n) for n in z.namelist() if n not in parts)
 assert H(a.output.read_bytes())==p['output_sha256'],'candidate bytes differ from verified local Word'
 a.report.write_text(json.dumps({'status':'verified_work_branch_candidate_not_main','input_sha256':p['input_sha256'],'output_sha256':p['output_sha256'],'count':len(rows),'parts':sorted(parts),'identical_outside_native_paragraphs':True,'inverse_restores_exact_original_xml':True},indent=1));print('applied',len(rows))
if __name__=='__main__':main()
