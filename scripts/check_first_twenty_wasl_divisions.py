#!/usr/bin/env python3
import argparse,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
FIRST=['-2','-1','0','1','2','3','4','5','6','6.5','7','8','8.5','9','10','11','12','12.4','12.5','13']
EXPECTED={'-2':15,'-1':6,'0':4,'1':3,'2':0,'3':1,'4':2,'5':7,'6':2,'6.5':0,'7':1,'8':0,'8.5':17,'9':0,'10':1,'11':3,'12':0,'12.4':1,'12.5':1,'13':0}
MANUAL_REQUIRED={'09D68268','40401937','038E911D','29690CEB','46CD6717','4EFFEDF4','7224D9AA','5BAB52B9','62868829','3003D06E','25C6D5BB','6765EC24','78C43245','47A8A428','55DBFD47','5D270097','5B8BE13F','167BBCEE','22032681','0571D60A','03D1AA7E','76BA15FA'}
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def ranges(root,repo):
 sections=[json.loads(x) for x in (repo/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
 wanted=[x for x in sections if x.get('kind')=='connection' and str(x.get('label')) in FIRST]
 starts={x['start'] for x in wanted};nexts={}
 for i,x in enumerate(sections[:-1]):
  if x in wanted:nexts[x['start']]=sections[i+1]['start']
 needed=starts|set(nexts.values());anchors={}
 for line in (repo/'data/paragraphs.jsonl').open(encoding='utf-8'):
  r=json.loads(line)
  if r['id'] in needed:anchors[r['id']]=r['para_id']
 assert [str(x['label']) for x in wanted]==FIRST
 body=root.find(W+'body');kids=list(body)
 def pos(pid):
  for i,ch in enumerate(kids):
   if any(p.get(PID)==pid for p in ch.iter(W+'p')):return i
  raise ValueError('missing boundary '+pid)
 return [(str(x['label']),pos(anchors[x['start']]),pos(anchors[nexts[x['start']]])) for x in wanted]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--repo',type=Path,default=Path('.'));a=ap.parse_args()
 r=json.loads(a.report.read_text(encoding='utf-8'))
 with ZipFile(a.word) as z:
  assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 body=root.find(W+'body');kids=list(body);got={}
 for label,a0,b0 in ranges(root,a.repo):
  got[label]=sum(1 for ch in kids[a0:b0] for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision')
 assert got==EXPECTED,(got,EXPECTED)
 assert sum(got.values())==64,sum(got.values())
 formatted={x['pid'] for x in r['formatted']}
 assert MANUAL_REQUIRED<=formatted,sorted(MANUAL_REQUIRED-formatted)
 assert r['formatted_count']==138,r['formatted_count']
 assert r['by_caption']['EarlyFitchContinuous']==38,r['by_caption']
 assert r['by_caption']['WaslFitchThroughTen']==21,r['by_caption']
 print(json.dumps({'status':'ok','first_twenty_connections':FIRST,'division_counts':got,'first_twenty_divisions':64,'manual_verified':len(MANUAL_REQUIRED)},ensure_ascii=False))
if __name__=='__main__':main()
