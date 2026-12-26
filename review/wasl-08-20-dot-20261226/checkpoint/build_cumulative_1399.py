import json,importlib.util,sys,base64,re
from pathlib import Path
from zipfile import ZipFile
p=Path(__file__).parent;sp=importlib.util.spec_from_file_location('m',p/'merge_exact_candidate_fragments.py');m=importlib.util.module_from_spec(sp);sys.modules['m']=m;sp.loader.exec_module(m)
h=m.h;enc=lambda x:base64.b64encode(x).decode();q=json.load(open(p/'candidate1241-inverse.json'));rows={r['paraId']:r for r in q['rows']};regions=q['regions'];ins=q['insertions'];used=set(rows)|{i for r in regions for i in r['old_ids']+r.get('new_text_ids',[])}|{i for r in ins+q['footnote_append'] for i in r['new_ids']};I=json.load(open(p/'inventory.json'));scope={r['paraId']:r for r in I['rows']+I['footnotes'] if r['paraId']};part='word/document.xml';post=[]
with ZipFile(p/'latest-main-4.docx') as z,ZipFile(p/'candidate1241.docx') as a:orig=z.read(part);current=a.read(part)
def ids_in(raw):return [i.decode().upper() for i in re.findall(rb'w14:paraId="([A-Fa-f0-9]{8})"',raw)]
def add(file,manifest,key,exclude=set(),rebase=set()):
 with ZipFile(file) as z:raw=z.read(part)
 r=[x for x in json.load(open(manifest))[key] if x['paraId'] not in exclude];ids={x['paraId'] for x in r};assert len(ids)==len(r) and used&ids==rebase,(file,used&ids)
 ds=m.nodes(raw,ids);os=m.nodes(orig,ids);cs=m.nodes(current,ids);a=m.fast_spans(orig,ids);b=m.fast_spans(raw,ids);c=m.fast_spans(current,ids)
 for x in r:
  i=x['paraId'];before=m.txt(os[i]);after=m.txt(ds[i]);assert i in scope and before==scope[i]['text'];assert x.get('before_sha256',h(before))==h(m.txt(cs[i])) and x.get('after_sha256',h(after))==h(after);s=a[i];t=b[i];u=c[i];o=orig[s.start:s.end];n=raw[t.start:t.end];assert (h(current[u.start:u.end])==rows[i]['new_raw_xml_sha256'] if i in rebase else o==current[u.start:u.end])
  rows[i]=dict(paraId=i,part=part,old_raw_xml_sha256=h(o),new_raw_xml_sha256=h(n),old_raw_xml_b64=enc(o),new_raw_xml_b64=enc(n));post.append(dict(paraId=i,after_sha256=h(after),source=file));used.add(i)
 print('rows',file,len(r),flush=True)
def region(file,first,last,expected_ids,sa=False,eb=False,allow_prior=set(),new_text_ids=[]):
 with ZipFile(file) as z:raw=z.read(part)
 a=m.fast_spans(orig,{first,last});b=m.fast_spans(raw,{first,last});c=m.fast_spans(current,{first,last})
 def cut(d,s):return d[s[first].end if sa else s[first].start:s[last].start if eb else s[last].end]
 x=cut(orig,a);y=cut(raw,b);cur=cut(current,c);oi=ids_in(x);ni=ids_in(y);assert oi==expected_ids,(file,oi,expected_ids);assert used&set(oi)==allow_prior,(file,used&set(oi),allow_prior);assert [i for i in ni if i in oi]==oi
 for i in allow_prior:assert i in rows;rows.pop(i)
 if not allow_prior:assert x==cur,(file,'original region differs from current')
 ds=m.nodes(raw,set(oi)|set(new_text_ids))
 for i in oi+new_text_ids:post.append(dict(paraId=i,after_sha256=h(m.txt(ds[i])),source=file));used.add(i)
 regions.append(dict(part=part,first=first,last=last,start_after=sa,end_before=eb,old=enc(x),new=enc(y),old_sha256=h(x),new_sha256=h(y),old_ids=oi,new_ids=ni,new_text_ids=new_text_ids));print('region',file,len(oi),len(new_text_ids),flush=True)
def insertion(file,anchor,following,ni):
 with ZipFile(file) as z:dest=z.read(part)
 a=m.fast_spans(orig,{anchor,following});b=m.fast_spans(dest,{anchor,following});assert a[anchor].end==a[following].start,(anchor,following);payload=dest[b[anchor].end:b[following].start];assert ids_in(payload)==ni and not used&set(ni)
 def bh(i):return h(orig[a[i].start:a[i].end])
 def ah(i):return rows[i]['new_raw_xml_sha256'] if i in rows else bh(i)
 ins.append(dict(part=part,anchor=anchor,following=following,anchor_before_sha256=bh(anchor),anchor_after_sha256=ah(anchor),following_before_sha256=bh(following),following_after_sha256=ah(following),payload=enc(payload),sha256=h(payload),new_ids=ni));d=m.nodes(dest,set(ni))
 for i in ni:post.append(dict(paraId=i,after_sha256=h(m.txt(d[i])),source=file));used.add(i)
 print('insertion',file,len(ni),flush=True)
def grouped(file,mf):
 groups={}
 for r in json.load(open(mf))['insertions']:groups.setdefault((r['insert_after'],r['next_existing_paraId']),[]).append(r['new_paraId'])
 for (a,b),ni in groups.items():insertion(file,a,b,ni)
def foot(file,ids):
 with ZipFile(file) as z:raw=z.read('word/footnotes.xml')
 r=q['footnote_append'][0];pl=base64.b64decode(r['payload'])
 for id in ids:
  z=re.search(rb'<w:footnote(?=[\s>])[^>]*w:id="'+str(id).encode()+rb'"[^>]*>',raw);assert z;end=raw.find(b'</w:footnote>',z.end())+len(b'</w:footnote>');block=raw[z.start():end];ni=ids_in(block);assert len(ni)==1 and not used&set(ni);used.update(ni);pl+=block;r['new_ids'].extend(ni);r['new_note_ids'].append(id)
 r.update(payload=enc(pl),sha256=h(pl))


# Exact independently reviewed W13 7–17 and W20 explanatory material.
add('wasl12-13-agent/W13-capacity-alternative-word-test.docx','wasl12-13-agent/W13-capacity-alternative-manifest.json','replacements')
add('wasl_18_20_work/wasl20_proof_signal_reviewed_uniform_candidate1113.docx','wasl_18_20_work/wasl20_proof_signal_reviewed_uniform_manifest.json','replacements')
# W15 seven, readmission four after W10 I, and local independent material 29.
for name in ['w15-remaining-seven','w15-w10-i-readmission','w15-more-independent-materials']:
 f='wasl14-15-work/'+name
 doc=f+('-objections-round2-local-test.docx' if name=='w15-remaining-seven' else '-round2-local-test.docx')
 add(doc,f+'-final-candidate-modelverified.json','edits')
# W16 direct and common exact references, W9 remaining; W19 one common premise.
add('wasl16-17-agent-20261226/candidate1113_w16_direct13.docx','wasl16-17-agent-20261226/candidate1113_w16_direct13_manifest.json','replacements')
add('wasl16-17-agent-20261226/candidate1110_w16w17_def4_common4.docx','wasl16-17-agent-20261226/candidate1110_w16w17_def4_common4_manifest.json','replacements',rebase={'0B9D3CA5','70F588EA','12934D49'})
add('agent-wasl08-09/w9-remaining-existing-local-word.docx','agent-wasl08-09/w9-remaining-existing-final-draft.json','patches')
add('wasl_18_20_work/wasl19_m3_native_run_candidate1241.docx','wasl_18_20_work/wasl19_m3_native_run_manifest.json','replacements')
# W17 exact paragraph and geometry patches independently approved after fourth correction.
f='wasl16-17-agent-20261226/candidate1241_w17_local41_fourth.docx';mf='wasl16-17-agent-20261226/candidate1241_w17_local41_fourth_portable_manifest.json'
add(f,mf,'rows')
for g in json.load(open(mf))['regions']:region(f,g['first'],g['last'],g['old_ids'],True,True)
# New signals extend existing insertion groups, rather than replacing any document.
def extend_native(file,anchor,following,newids):
 with ZipFile(file) as z:raw=z.read(part)
 curr=m.fast_spans(current,{anchor,following});dest=m.fast_spans(raw,{anchor,following})
 assert curr[anchor].end==curr[following].start
 for i in (anchor,following):assert current[curr[i].start:curr[i].end]==raw[dest[i].start:dest[i].end],(file,i)
 payload=raw[dest[anchor].end:dest[following].start];assert ids_in(payload)==newids and not used&set(newids)
 matching=[r for r in ins if r['new_ids'][-1]==anchor and r['following']==following];assert len(matching)==1
 r=matching[0];old=base64.b64decode(r['payload']);assert ids_in(old)==r['new_ids'];r['payload']=enc(old+payload);r['sha256']=h(old+payload);r['new_ids'].extend(newids);used.update(newids);print('extended',file,len(newids),flush=True)
f='wasl16-17-agent-20261226/candidate1113_signal_sadra.docx';mf='wasl16-17-agent-20261226/candidate1113_signal_sadra_insertion_manifest.json'
extend_native(f,'4931E6A1','5F71591A',[r['new_paraId'] for r in json.load(open(mf))['insertions']]);foot(f,[60303])
f='wasl12-13-agent/W12-avicenna-motion-word-test.docx';extend_native(f,'6CBBEED7','1A5270C1',['7CDEB9FC']);foot(f,[60106])
add('wasl12-13-agent/safe07-complete-word-test.docx','wasl12-13-agent/safe07-complete-manifest.json','replacements')
for r in ins:
 if r['anchor'] in rows:r['anchor_after_sha256']=rows[r['anchor']]['new_raw_xml_sha256']
 if r['following'] in rows:r['following_after_sha256']=rows[r['following']]['new_raw_xml_sha256']
q['rows']=list(rows.values());q.pop('output_sha256',None);n=len(used);assert n==1399,n
(p/'candidate1399-inverse.json').write_text(json.dumps(q,indent=1));(p/'candidate1399-new-anchors.json').write_text(json.dumps(post,indent=1));print('total',n)
