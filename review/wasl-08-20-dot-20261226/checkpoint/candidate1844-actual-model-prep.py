import json,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree
p=Path('root-wasl-checkpoint');n=1844
H=lambda s:hashlib.sha256(s.encode() if isinstance(s,str) else s).hexdigest()
q=json.load(open(p/f'candidate{n}-inverse.json'));ids={r['paraId'] for r in q['rows']}|{i for r in q['regions'] for i in r['old_ids']+r.get('new_text_ids',[])}|{i for r in q['insertions']+q['footnote_append'] for i in r['new_ids']};assert len(ids)==n
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';P='http://schemas.microsoft.com/office/word/2010/wordml'
d={}
with ZipFile(p/f'candidate{n}.docx') as z:
 for part in ['word/document.xml','word/footnotes.xml']:
  for _,e in etree.iterparse(z.open(part),events=('end',),tag='{'+W+'}p'):
   i=e.get('{'+P+'}paraId')
   if i in ids:
    t=''.join(e.xpath('.//w:t/text()',namespaces={'w':W}));assert i not in d;d[i]=dict(id=i,side='actual_cumulative_word',text=t,sha256=H(t))
   e.clear()
assert set(d)==ids
old=json.load(open(p/'candidate1741-actual-model-results.json'))
sources=[str(p/'candidate1741-actual-model-results.json'),
'wasl10-11-draft-20261226/W11-independent-material-native-model-results.json',
'wasl_18_20_work/wasl18_partition22_reviewed_actual_word_model_results.json',
'agent-wasl08-09/w8-proofs9-10-1661-final-model-results.json',
'wasl16-17-agent-20261226/candidate1606_w16_reception11_actual_or_stage_model_results.json',
'wasl16-17-agent-20261226/candidate1606_w17_final13_actual_or_stage_model_results.json',
'wasl16-17-agent-20261226/candidate1606_w17_objections28_final_actual_or_stage_model_results.json']
lookup={}
for f in sources:
 j=json.load(open(f));ms=j['models'];L={}
 for k in ('farras','arabert'):
  a=ms[k];assert a['revision']==old['models'][k]['revision'] and a['weights_sha256']==old['models'][k]['weights_sha256'],f
  l={}
  for r in a['rows']:
   if f!=sources[0] and not any(s in r['side'].lower() for s in ['actual','word','post']):continue
   l[r['id'],r['sha256']]=r
  L[k]=l
 for key in L['farras'].keys()&L['arabert'].keys():
  if key[0] in d and d[key[0]]['sha256']==key[1] and key not in lookup:lookup[key]={'source':f,'models':{k:L[k][key] for k in L}}
 print(f,len(L['farras']),len(lookup))
reuse=[];fresh=[]
for r in d.values():
 k=(r['id'],r['sha256'])
 if k in lookup:
  obj=lookup[k];t=r['text']
  for x in obj['models'].values():
   assert not x['truncated'];end=0
   for s in x['segments']:
    assert not s['truncated'] and s['sha256']==H(t[s['start']:s['end']]) and s['start']<=end;end=max(end,s['end'])
   assert end==len(t)
  reuse.append(dict(r,**obj))
 else:fresh.append(r)
(p/f'candidate{n}-actual-model-input.json').write_text(json.dumps(fresh,ensure_ascii=False,indent=1));(p/f'candidate{n}-actual-model-reuse.json').write_text(json.dumps(reuse,ensure_ascii=False,indent=1));print('total',len(fresh),len(reuse))
