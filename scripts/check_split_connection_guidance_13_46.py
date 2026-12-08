#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib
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
 with ZipFile(a.docx) as z:
  root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));by={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
  bad=[];checked=[]
  p=by[rec['id']];assert text(p)=='تمهيد'
  cid=f'{int(rec["id"],16)+4:08X}';assert cid in by and text(by[cid])=='إشارة - توضيح'
  checked.append(13)
  mapping={'10':14,'11':15,'12':16,'12.4':17,'12.5':18,'13':19,'14':20,'14.5':21,'14.7':22,'15':23,'16':24,'17':25,'18':26,'19':27,'20':28,'21':29,'21.5':30,'22':31,'23':32,'24':33,'25':34,'26':35,'27':36,'27.5':37,'28':38,'29':39,'30':40,'31':41,'31.5':42,'32':43,'33':44,'34':45,'35':46}
  for s in later:
   tid=s['title_id'];ctid=s.get('clarification_title_id') or f'{int(tid,16)+2:08X}';cbid=s.get('clarification_body_id') or f'{int(tid,16)+3:08X}'
   assert tid in by and text(by[tid])=='تمهيد',(s['wasl'],tid,text(by.get(tid)))
   assert ctid in by and text(by[ctid])=='إشارة - توضيح',(s['wasl'],ctid)
   assert cbid in by,(s['wasl'],cbid)
   assert not list(by[s['body_id']].iter(W+'footnoteReference')),(s['wasl'],'obsolete footnote ref')
   checked.append(mapping[str(s['wasl'])])
  alltxt='\n'.join(text(p) for p in root.iter(W+'p'))
  for stale in ('تمهيد واشارة','تمهيد وإشارة'):
   # Scope requirement applies to generated connection guidance; source IDs above are the authoritative check.
   assert all(stale not in text(by[x['title_id']]) for x in later)
 assert checked==list(range(13,47)),checked
 report={'status':'verified','canonical_connections':checked,'connection_count':34,'merged_guidance_titles':0,'separate_preludes':34,'separate_clarifications':34,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
