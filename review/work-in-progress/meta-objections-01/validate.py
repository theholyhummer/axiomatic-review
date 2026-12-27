from zipfile import ZipFile
from lxml import etree as E
import json,hashlib,sys
from pathlib import Path
p=Path(__file__).resolve().parent; z=ZipFile(sys.argv[1]);r=json.loads((p/'native-report.json').read_text());root=E.fromstring(z.read('word/document.xml'));fn=E.fromstring(z.read('word/footnotes.xml'));n={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'};ids={x['paraId']:x for x in r['new_paragraphs']};act={}; rail=[]
for q in root.xpath('.//w:p[@w14:paraId]',namespaces=n):
 a=q.get('{'+n['w14']+'}paraId')
 if a in ids:
  assert a not in act
  text=''.join(q.xpath('.//w:t/text()',namespaces=n))
  assert text==ids[a]['text'],(a,text,ids[a]['text'])
  act[a]=text
  if q.xpath('ancestor::w:tbl',namespaces=n):rail.append(a)
assert set(act)==set(ids)
notes=json.loads((p/'notes.json').read_text())
for k,i in r['new_footnotes'].items():
 actual=''.join(fn.xpath(f'.//w:footnote[@w:id="{i}"]//w:t/text()',namespaces=n)).strip()
 assert actual==notes[k],(k,actual)
# Model lookup by exact hashes and all windows
raw=[json.loads((p/f).read_text()) for f in ('models-final-output.json','models-ayer-output.json','models-v6-output.json')]
mt={}
for name in ('farras','arabert'):
 ix={x['text_sha256']:x for d in raw for x in d['models'][name]}
 rows=[(x['paraId'],x['text']) for x in ids.values() if x['role'] not in ('H','SH')]
 rows += [(k,v) for k,v in notes.items()]
 vals=[]
 for a,text in rows:
  h=hashlib.sha256(text.encode()).hexdigest()
  assert h in ix,(name,a)
  assert ix[h]['untruncated'] and sum(w['end_token']-w['start_token'] for w in ix[h]['windows'])==ix[h]['body_tokens']
  vals.append(a)
 mt[name]=len(vals)
report={'actual_body_paragraphs':len(act),'actual_notes':len(notes),'actual_fitch_steps':rail,'model_coverage_from_native_text_exact':mt,'sha256':hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest()}
print(json.dumps(report,ensure_ascii=False,indent=2));(p/'native-verified.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
