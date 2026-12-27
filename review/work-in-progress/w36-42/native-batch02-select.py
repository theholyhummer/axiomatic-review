from pathlib import Path
import json,hashlib,zipfile,re
from lxml import etree as E
P=Path('w36-42-global');D=Path('w36-42-global/w36-batch01-pilot-NOT-RELEASE.docx');m={r['id']:r for r in json.load(open(P/'batch02-w36-definitions-proof.json')) if r['status']=='local'}
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}';rows=[];skip=[]
with zipfile.ZipFile(D) as z:
 for _,p in E.iterparse(z.open('word/document.xml'),tag=W+'p',events=('end',)):
  id=p.get(W14+'paraId')
  if id in m:
   r=m[id];ts=list(p.iter(W+'t'));old=[t.text or '' for t in ts];tx=''.join(old)
   flags=[x for x in ['footnoteReference','endnoteReference','fldChar','instrText','drawing','object','hyperlink','commentReference','tab','br'] if any(p.iter(W+x))]
   if flags or tx!=r['broad']:skip.append({'id':id,'flags':flags,'source_diff':tx!=r['broad']});p.clear();continue
   styles=[]
   for t in ts:
    if not t.text:continue
    rp=t.getparent().find(W+'rPr');styles.append(E.tostring(rp,method='c14n',exclusive=True) if rp is not None else b'')
   non=[i for i,v in enumerate(old) if v]
   if not non or len(set(styles))>1:skip.append({'id':id,'flags':['differentiated style'],'old_slots':old,'after':r['after']});p.clear();continue
   ns=['' for _ in old];ns[non[0]]=r['after']
   rows.append({'id':id,'original':tx,'after':r['after'],'old_slots':old,'new_slots':ns})
  p.clear()
  if id=='260FE892':break
print('local',len(m),'native',len(rows),'skip',len(skip),[x['id'] for x in skip])
(P/'native-batch02-selection.json').write_text(json.dumps({'base_sha256':hashlib.sha256(D.read_bytes()).hexdigest(),'selected':rows,'excluded':skip},ensure_ascii=False,indent=1))
