"""Recover exact isolated ethics candidate chain, without touching original or main.
Download three *-pack.json files from work/dot-ethics-schools-01 first.
Run in root workspace; writes only ethics-schools-work.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import deepcopy
from lxml import etree as E
import json,gzip,base64,hashlib,re
P=Path('ethics-schools-work');H=lambda b:hashlib.sha256(b).hexdigest()
chain=[('native-report-v5-pack.json','native-report-v5.json','ethics-zero-mill-native-v5.docx'),('kant-native-report-v4-pack.json','kant-native-report-v4.json','ethics-kant-native-v4.docx'),('aristotle-native-report-v2-pack.json','aristotle-native-report-v2.json','ethics-aristotle-native-v2.docx')]
src=Path('recovery/r2-reviewed.docx')
for pack_name,report_name,out_name in chain:
 pack=json.loads((P/pack_name).read_text())
 rb=gzip.decompress(base64.b64decode(pack['report_gzip_b64']))
 assert H(rb)==pack['report_sha']
 r=json.loads(rb);assert H(src.read_bytes())==r['source_sha']==pack['source_sha']
 (P/report_name).write_bytes(rb)
 with ZipFile(src) as z:
  raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml')
  assert H(raw)==r['old_document_sha'] and H(fraw)==r['old_footnotes_sha']
  f=gzip.decompress(base64.b64decode(r['fragment_gzip_b64']));fp=gzip.decompress(base64.b64decode(r['footnotes_gzip_b64']))
  def get(k):
   a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S))
   assert len(a)==1,(k,len(a));return a[0].group()
  a=get(r['after']);pos=raw.index(a)+len(a);assert raw[pos:].lstrip().startswith(get(r['next']))
  fpos=fraw.rindex(b'</w:footnotes>')
  dnew=raw[:pos]+f+raw[pos:];fnew=fraw[:fpos]+fp+fraw[fpos:]
  assert H(dnew)==r['new_document_sha'] and H(fnew)==r['new_footnotes_sha']
  assert dnew[:pos]+dnew[pos+len(f):]==raw and fnew[:fpos]+fnew[fpos+len(fp):]==fraw
  E.fromstring(dnew);E.fromstring(fnew)
  dst=P/out_name
  with ZipFile(dst,'w') as out:
   for item in z.infolist():out.writestr(deepcopy(item),dnew if item.filename=='word/document.xml' else fnew if item.filename=='word/footnotes.xml' else z.read(item.filename))
  with ZipFile(dst) as out:
   assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
  assert H(dst.read_bytes())==r['candidate_sha']==pack['candidate_sha'],(out_name,H(dst.read_bytes()),r['candidate_sha'])
  print(out_name,r['candidate_sha'],len(r['rows']),len(r['new_notes']))
 src=dst
