import argparse,json,hashlib,collections
from pathlib import Path
from zipfile import ZipFile
from lxml import etree
p=Path(__file__).parent;ap=argparse.ArgumentParser();ap.add_argument('n',type=int);a=ap.parse_args();n=a.n
H=lambda s:hashlib.sha256(s.encode() if isinstance(s,str) else s).hexdigest()
inv=json.load(open(p/'inventory.json'));old=inv['rows']+inv['footnotes'];q=json.load(open(p/f'candidate{n}-inverse.json'));ver=json.load(open(p/f'candidate{n}-verification.json'));assert H((p/f'candidate{n}.docx').read_bytes())==ver['output_sha256']
prior={r['paraId']:r for r in (json.loads(l) for l in open(p/'coverage-status-root-0420.jsonl'))};old_by={r['paraId']:r for r in old if r['paraId']};text_ids={r['paraId'] for r in q['rows']}|{i for r in q['regions'] for i in r['old_ids']};new_ids={i for r in q['regions'] for i in r.get('new_text_ids',[])}|{i for r in q['insertions']+q['footnote_append'] for i in r['new_ids']};geo={r['paraId'] for r in q.get('geometry_rows',[])};assert not text_ids&new_ids and len(text_ids|new_ids)==n
structural_ids={i for r in q['regions'] for i in r['new_ids'] if i not in r['old_ids'] and i not in r.get('new_text_ids',[])}
wanted=set(old_by)|new_ids|structural_ids;found={};W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';P='http://schemas.microsoft.com/office/word/2010/wordml'
with ZipFile(p/f'candidate{n}.docx') as z:
 for name in ('word/document.xml','word/footnotes.xml'):
  for _,e in etree.iterparse(z.open(name),events=('end',),tag='{'+W+'}p'):
   i=e.get('{'+P+'}paraId')
   if i in wanted:
    assert i not in found
    t=''.join(e.xpath('.//w:t/text()',namespaces={'w':W}));found[i]={'part':name,'text_sha256':H(t),'text':t}
   e.clear()
ranges=[]
for r in q['regions']:
 x=old_by[r['first']]['index'];y=old_by[r['last']]['index'];assert x<=y
 ranges.append((x,y,r['first'],r['last']))
records=[]
for r in old:
 i=r['paraId'];t=r['text'];idx=r.get('index');z=dict(paraId=i,position=idx,original_xpath=r.get('xpath'),part=r['part'],original_text_sha256=r['sha256'],original_xml_sha256=r['xml_sha256'],original_previous=r.get('previous'),original_following=r.get('following'),footnote_ids=r.get('footnote_ids',[r.get('footnote_id')] if r.get('footnote_id') else []),final_main_published=False)
 if i in text_ids:
  assert i in found;z.update(status='word_work_branch_actual_verified',actual=found[i],text_changed=(found[i]['text']!=t))
 elif i in geo:
  assert i in found and found[i]['text']==t;z.update(status='geometry_only_verified_work_branch_text_not_changed',actual=found[i],text_changed=False)
 elif not t.strip():
  rr=[(a,b) for x,y,a,b in ranges if r['part']=='word/document.xml' and x<idx<y]
  if i and i in found:assert found[i]['text']==t
  # Original ID-less blank paragraphs are addressed by index and exact region/native non-spliced XML.
  z.update(status='empty_original_within_exact_geometry_region' if rr else 'empty_original_not_a_text_edit',geometry_regions=rr,preserved_native_paraId=(i in found if i else None),text_changed=False)
 else:
  assert i in found and found[i]['text']==t,(i,found.get(i),t)
  x=prior.get(i,{});z.update(status=x.get('status','original_text_pending_individual_review'),actual=found[i],text_changed=False,individual_review_evidence=x.get('individual_review_evidence'),specific_reason=x.get('specific_reason'))
 records.append(z)
for i in sorted(new_ids|structural_ids):
 assert i in found;z=found[i];records.append(dict(paraId=i,part=z['part'],status='new_native_geometry_id' if i in structural_ids else 'new_native_text_or_footnote_actual_verified',actual=z,final_main_published=False))
assert len(records)==len(old)+len(new_ids|structural_ids)
c=collections.Counter(x['status'] for x in records);print('count',len(records),'original',len(old),'new text',len(new_ids),'original text',len(text_ids),'structural IDs',len(structural_ids),'statuses',c)
with open(p/f'coverage-full-candidate{n}.jsonl','w') as f:
 for r in records:f.write(json.dumps(r,ensure_ascii=False)+'\n')
