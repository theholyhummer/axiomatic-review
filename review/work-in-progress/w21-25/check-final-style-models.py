import json,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
D=Path('colleague-w21-25');G=Path('colleague-w17-18');W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';h=lambda s:hashlib.sha256(s.encode()).hexdigest();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def extract(path,ids,part='word/document.xml'):
 with ZipFile(path) as z,z.open(part) as f:
  out={}
  for _,p in E.iterparse(f,events=('end',),tag=W+'p',huge_tree=True):
   k=p.get(P)
   if k in ids:out[k]=''.join(t.text or '' for t in p.iter(W+'t'))
   p.clear()
  return out
delta=json.load(open(D/'contrastive-delta-model-raw.json'));assert delta['status']=='complete'
for d,filename,base,model,ids,notes in [
 (D,'w21-native-style-candidate.docx',Path('root-no-deferral/broad-native-pilot.docx'),'w21-model-raw.json',{r['id'] for r in json.load(open(D/'w21-model-final-manifest.json'))['rows']},set()),
 (G,'w17-18-native-style-candidate.docx',Path('recovery/r2-reviewed.docx'),'model-final-raw.json',set((G/'native-body-anchors.txt').read_text().split()),{n['paraId'] for r in json.load(open(G/'w17-native-doctrine-ledger.json'))['entries'] for n in r.get('footnotes',[])})]:
 p=d/filename;old=extract(base,ids);new=extract(p,ids);fn=extract(p,notes,'word/footnotes.xml') if notes else {};assert len(new)==len(ids) and len(fn)==len(notes)
 exact={(k,'new',h(t)) for k,t in new.items()}|{(k,'old',h(t)) for k,t in old.items() if t!=new[k]}|{(k,'new',h(t)) for k,t in fn.items()}
 original=json.load(open(d/model));report={'candidate_sha256':sha(p),'base_sha256':sha(base),'actual_visible_body_ids':len(ids),'actual_native_note_ids':len(notes),'models':{}}
 for m,d1 in original['models'].items():
  d2=delta['models'][m];assert d1['revision']==d2['revision'] and d1['weights_sha256']==d2['weights_sha256']
  seen={(r['id'],r['side'],r['sha256']):r for r in d1['rows']+d2['rows']}
  assert exact<=seen.keys(),(m,exact-seen.keys())
  assert not any(seen[k]['truncated'] or any(s['truncated'] for s in seen[k]['segments']) for k in exact)
  report['models'][m]={'versions':len(exact),'revision':d1['revision'],'weights_sha256':d1['weights_sha256'],'all_visible_hashes_match':True,'no_truncation':True}
 report['note']='Exact actual Word visible text matched to local model scores; unchanged paragraphs reuse exact prior evidence. No proof of human authorship. Visual Word check pending.'
 (d/'actual-final-style-model-evidence.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print(d,report)
