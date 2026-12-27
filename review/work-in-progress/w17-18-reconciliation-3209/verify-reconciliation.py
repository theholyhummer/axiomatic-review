from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,hashlib,statistics,re
p=Path(__file__).resolve().parent;r=json.loads((p/'reconciliation-native.json').read_text());z=ZipFile(p/'reconciled-pilot.docx')
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
doc=E.fromstring(z.read('word/document.xml'));notes=E.fromstring(z.read('word/footnotes.xml'));text=lambda q:''.join(t.text or '' for t in q.iter(W+'t'))
ps={a.get(P):text(a) for a in doc.iter(W+'p') if a.get(P)};ns={a.get(P):text(a) for a in notes.iter(W+'p') if a.get(P)}
old=json.loads((p/'prior-actual-text.json').read_text());patch={x['id']:x['B'] for x in r['replacements']};new={x['id']:x['text'] for x in r['insertions']};nn={x['paraId']:' '+x['text'] for x in r['new_notes']}
for k,v in old.items():assert ps[k]==patch.get(k,v),(k,ps[k],patch.get(k,v))
for k,v in new.items():assert ps[k]==v
for k,v in nn.items():assert ns[k]==v,(k,ns[k],v)
raw=json.loads((p/'models-output.json').read_text());sumr={}
texts={**patch,**new,**nn}
for m,arr in raw['models'].items():
 idx={x['text_sha256']:x for x in arr}
 used=[];key='ai' if m=='farras' else 'AI-generated'
 for k,t in texts.items():
  h=hashlib.sha256(t.encode()).hexdigest();assert h in idx,(m,k)
  x=idx[h];assert x['untruncated'] and sum(w['end_token']-w['start_token'] for w in x['windows'])==x['body_tokens']
  used.append(max(w['scores'][key] for w in x['windows']))
 sumr[m]={'both_drafts':len(arr),'actual_text_count':len(used),'median_AI_indicator':statistics.median(used),'all_untruncated':True}
allnew={**patch,**new}
flags=[]
for k,t in allnew.items():
 for flag,pattern in [('forbidden_word','فحسب'),('deferral','دليل مستقل|دليل زائد|برهان مستقل|يحتاج.{0,15}برهان|يحتاج.{0,15}دليل'),('contrast','(?:ليس|ليست|لم|لا) [^.!؟؛]{1,130}(?:وإنما|وأنما| بل )'),('ranges','[٠-٩0-9][–-][٠-٩0-9]')]:
  if re.search(pattern,t):flags.append({'anchor':k,'flag':flag,'text':t})
report={'prior_scope_native_preserved':len(old),'replacements':len(patch),'new_paragraphs':len(new),'new_notes':len(nn),'cumulative_paragraph_count':len(old)+len(new),'cumulative_notes':15,'new_models':sumr,'flags':flags,'candidate_sha256':r['candidate_sha256']}
(p/'verification-summary.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps(report,ensure_ascii=False))
