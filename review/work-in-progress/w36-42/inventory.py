import json,hashlib,zipfile,re
from pathlib import Path
import xml.etree.ElementTree as ET
D=Path('w36-42-global')
files={'old':Path('recovery/source-r2.docx'),'reviewed':Path('recovery/r2-reviewed.docx'),'broad':Path('root-no-deferral/broad-native-pilot.docx')}
bounds=['73DA6216','5B334040','31D3CBE9','1AEC9942','6F27938F','1E87BDB4','39A8D480','260FE892']
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
ID='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
def digest(t):return hashlib.sha256(t.encode()).hexdigest()
def extract(path):
 out=[];on=False;w=None
 with zipfile.ZipFile(path) as z:
  with z.open('word/document.xml') as f:
   for ev,e in ET.iterparse(f,events=('end',)):
    if e.tag==W+'p':
     i=e.get(ID);t=''.join(x.text or '' for x in e.iter(W+'t'))
     if i in bounds:
      if i==bounds[-1]:break
      on=True;w=36+bounds.index(i)
     if on:
      refs=[x.get(W+'id') for x in e.iter(W+'footnoteReference')]
      if t.strip() or refs:out.append({'id':i,'wasl':w,'text':t,'sha':digest(t),'notes':refs})
     e.clear()
  ids={i for a in out for i in a['notes']};notes={}
  if ids:
   with z.open('word/footnotes.xml') as f:
    for ev,e in ET.iterparse(f,events=('end',)):
     if e.tag==W+'footnote':
      i=e.get(W+'id')
      if i in ids:
       notes[i]=[{'id':p.get(ID),'text': ''.join(x.text or '' for x in p.iter(W+'t'))} for p in e.iter(W+'p')]
      e.clear()
 return out,notes
allr={k:extract(p) for k,p in files.items()}
for k,(a,n) in allr.items():
 (D/f'{k}-inventory.json').write_text(json.dumps({'anchors':a,'notes':n},ensure_ascii=False,indent=1))
 if any(x['id'] is None for x in a):print('missing ids',k,sum(x['id'] is None for x in a))
 ids=[x['id'] for x in a if x['id']]
 if len(set(ids))!=len(ids):print('duplicate',k)
old={x['id']:x for x in allr['old'][0] if x['id']};rev={x['id']:x for x in allr['reviewed'][0] if x['id']};bro={x['id']:x for x in allr['broad'][0] if x['id']}
summary={'source_sha':{k:hashlib.sha256(p.read_bytes()).hexdigest() for k,p in files.items()},'bounds':bounds,'sections':[]}
for w in range(36,43):
 rows=[]
 for x in allr['broad'][0]:
  if x['wasl']!=w:continue
  i=x['id'];a=old.get(i);b=rev.get(i)
  rows.append({'id':i,'wasl':w,'broad':x,'reviewed':b,'original':a,'changed_in_broad':b is None or b['sha']!=x['sha'],'changed_since_source':a is None or a['sha']!=x['sha']})
 (D/f'W{w}-comparison.json').write_text(json.dumps(rows,ensure_ascii=False,indent=1))
 counts={k:sum(x['wasl']==w for x in allr[k][0]) for k in files}
 summary['sections'].append({'w':w,'title':rows[1]['broad']['text'],'counts':counts,'changed_broad':sum(x['changed_in_broad'] for x in rows),'changed_since_source':sum(x['changed_since_source'] for x in rows),'notes':sum(len(x['broad']['notes']) for x in rows),'missing_broad':len([x for x in allr['reviewed'][0] if x['wasl']==w and x['id'] not in bro]),'missing_source':len([x for x in allr['old'][0] if x['wasl']==w and x['id'] not in bro])})
(D/'inventory-summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2))
print(json.dumps(summary,ensure_ascii=False,indent=2))
