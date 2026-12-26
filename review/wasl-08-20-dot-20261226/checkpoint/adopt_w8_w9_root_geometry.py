import json,base64,sys,hashlib,re,importlib.util
from zipfile import ZipFile
from pathlib import Path
p=Path(__file__).parent;sp=importlib.util.spec_from_file_location('m',p/'merge_exact_candidate_fragments.py');m=importlib.util.module_from_spec(sp);sys.modules['m']=m;sp.loader.exec_module(m)
H=lambda b:hashlib.sha256(b).hexdigest();enc=lambda x:base64.b64encode(x).decode();dec=base64.b64decode
patch=p/'candidate1516-inverse.json';q=json.load(open(patch));a=json.load(open('agent-wasl08-09/candidate1113-W8W9-root-geometry-patch.json'))
P=re.compile(rb'<w:pBdr>.*?</w:pBdr>',re.S);assert len(a['patches'])==63
ids={r['paraId'] for r in a['patches']};scope={x['paraId']:x for x in json.load(open(p/'inventory.json'))['rows'] if x['paraId']}
with ZipFile(p/'latest-main-4.docx') as z,ZipFile(p/'candidate1399.docx') as zz:orig=z.read('word/document.xml');curr=zz.read('word/document.xml')
os=m.fast_spans(orig,ids);cs=m.fast_spans(curr,ids);rows={r['paraId']:r for r in q['rows']};regions=q['regions'];geom=[];history=[];skipped=[]
for r in a['patches']:
 i=r['paraId'];assert i in scope and scope[i]['position']<20300 if 'position' in scope[i] else True
 b0=r['raw_before_xml'].encode();b1=r['raw_after_xml'].encode();assert H(b0)==r['raw_before_sha256'] and H(b1)==r['raw_after_sha256'];assert P.sub(b'',b0)==b1
 c=cs[i];raw=curr[c.start:c.end];matches=P.findall(raw)
 if not matches:skipped.append({'paraId':i,'reason':'already no paragraph border'});continue
 if matches!=P.findall(b0):skipped.append({'paraId':i,'reason':'border different from reviewed source; hold'});continue
 new=P.sub(b'',raw);assert new!=raw
 if i in rows:
  t=rows[i];assert dec(t['new_raw_xml_b64'])==raw,(i,'pending text overlap')
  t['new_raw_xml_b64']=enc(new);t['new_raw_xml_sha256']=H(new);kind='existing text row'
 elif any(i in x['old_ids'] for x in regions):
  rr=[x for x in regions if i in x['old_ids']]; assert len(rr)==1;rr=rr[0];payload=dec(rr['new']);assert payload.count(raw)==1;payload=payload.replace(raw,new,1);rr['new']=enc(payload);rr['new_sha256']=H(payload);kind='existing text region'
 else:
  old=orig[os[i].start:os[i].end];assert old==raw
  geom.append(dict(paraId=i,part='word/document.xml',old_raw_xml_b64=enc(old),new_raw_xml_b64=enc(new),old_raw_xml_sha256=H(old),new_raw_xml_sha256=H(new),geometry_only=True));kind='geometry only'
 history.append(dict(paraId=i,old_raw_sha256=H(raw),new_raw_sha256=H(new),reason=r['reason'],kind=kind))
for r in q['insertions']:
 if r['anchor'] in rows:r['anchor_after_sha256']=rows[r['anchor']]['new_raw_xml_sha256']
 if r['following'] in rows:r['following_after_sha256']=rows[r['following']]['new_raw_xml_sha256']
 for g in geom:
  if r['anchor']==g['paraId']:r['anchor_after_sha256']=g['new_raw_xml_sha256']
  if r['following']==g['paraId']:r['following_after_sha256']=g['new_raw_xml_sha256']
q['geometry_rows']=geom;q['geometry_history']=history;q['geometry_held']=skipped+a['held_paraIds'];q.pop('output_sha256',None);patch.write_text(json.dumps(q,indent=1));print('geometry',len(history),'only',len(geom),'skipped',skipped)
