from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,hashlib,gzip,copy
D=Path(__file__).parent
B=D/'ibn-logic-native-final-v2-recreated.docx';O=D/'ibn-logic-native-long-v4.docx';L=json.loads((D/'long-v4-native-ledger.json').read_text());R=json.loads((D/'native-final-v2-report.json').read_text())
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';ID=W+'id';DOC='word/document.xml';FN='word/footnotes.xml';SPACE='{http://www.w3.org/XML/1998/namespace}space'
sha=lambda b:hashlib.sha256(b).hexdigest()
def parse(b):return E.fromstring(b,parser=E.XMLParser(huge_tree=True))
def canon(n):return E.tostring(n,method='c14n',exclusive=True)
def txt(n):return ''.join(t.text or '' for t in n.iter(W+'t'))
def refs(n):return [r.get(ID) for r in n.iter(W+'footnoteReference')]
def pid(n):return n.get(P)
note_markers={'R02':'وفي التصديق دعوى حصر معرفة المطلوب في القياس ودعوى إفادته العلم.','R04':'(§٦٨١).','I00':'(§١١).','I05':'(صدر المقام الرابع، فصل المقام الثالث).','I06':'(المقام الرابع، فصل الدليل ما كان موصلا إلى المطلوب).','I10':'(خاتمة المقام الثاني).','I11':'(المقام الثالث، فصل بطلان منع المنطقيين الاحتجاج بالمتواترات والمجربات والحدسيات).'}
def scrub(n):
 q=copy.deepcopy(n)
 for t in q.iter(W+'t'):
  t.text='';t.attrib.pop(SPACE,None)
 return canon(q)
def slot(t,s):
 t.text=s
 if s!=s.strip():t.set(SPACE,'preserve')
 else:t.attrib.pop(SPACE,None)
assert not O.exists()
with ZipFile(B) as z:
 root=parse(z.read(DOC));notes=parse(z.read(FN));body=root.find(W+'body');by={pid(p):p for p in root.iter(W+'p') if pid(p)}
 assert len(by)==sum(bool(pid(p)) for p in root.iter(W+'p'))
 for v in R['records']:assert txt(by[v['anchor']])==v['text'],v['anchor']
 actualnotes={n.get(ID):n for n in notes}
 for n in R['notes']:
  assert n['id'] in actualnotes and txt(actualnotes[n['id']]).strip()==n['text']
  assert refs(by[n['anchor']]).count(n['id'])==1
 for n in R['source_checks']:assert txt(by[n['anchor']])==n['actual'],n['anchor']
 before_doc=sha(canon(root));before_note=sha(canon(notes));before_refs=refs(root)
 changed={v['anchor'] for v in L['replacements']};assert len(changed)==52
 unaffected={k:sha(canon(v)) for k,v in by.items() if k not in changed}
 before_top={i:sha(canon(n)) for i,n in enumerate(body) if not (set(p.get(P) for p in n.iter(W+'p'))&changed)}
 ops=[];native=[]
 for v in L['replacements']:
  k=v['anchor'];q=by[k];old=txt(q);new=v['new'];assert old==v['old'] and sha(old.encode())==v['old_sha256']
  old_xml=E.tostring(q,encoding='unicode');old_hash=sha(canon(q));nontext=scrub(q)
  ts=list(q.iter(W+'t'));old_slots=[t.text or '' for t in ts];old_spaces=[t.get(SPACE) for t in ts];rr=refs(q)
  if rr:
   assert len(rr)==1 and len(ts)==2,(k,len(rr),len(ts))
   marker=note_markers[v['host']];assert new.count(marker)==1,(k,marker,new)
   j=new.index(marker)+len(marker);new_slots=[new[:j],new[j:]]
  else:
   assert len(ts)==1,(k,len(ts));new_slots=[new]
  for t,s in zip(ts,new_slots):slot(t,s)
  assert txt(q)==new and scrub(q)==nontext and refs(q)==rr
  ops.append({'host':v['host'],'anchor':k,'type':v['type'],'old':old,'new':new,'old_slots':old_slots,'new_slots':new_slots,'old_spaces':old_spaces,'new_spaces':[t.get(SPACE) for t in ts],'old_xml':old_xml,'new_xml':E.tostring(q,encoding='unicode'),'old_c14_sha':old_hash,'new_c14_sha':sha(canon(q)),'old_text_sha':sha(old.encode()),'new_text_sha':sha(new.encode()),'note_ids':rr})
  native.append({'anchor':k,'host':v['host'],'text':new,'text_sha256':sha(new.encode())})
 assert {k:sha(canon(by[k])) for k in unaffected}==unaffected
 assert {i:sha(canon(body[i])) for i in before_top}==before_top
 assert refs(root)==before_refs and sha(canon(notes))==before_note
 for n in R['source_checks']:assert txt(by[n['anchor']])==n['actual'],n['anchor']
 with ZipFile(O,'w') as out:
  out.comment=z.comment
  for inf in z.infolist():out.writestr(copy.copy(inf),E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True) if inf.filename==DOC else z.read(inf.filename))
 with ZipFile(O) as q:
  assert q.testzip() is None and all(q.read(k)==z.read(k) for k in z.namelist() if k!=DOC)
  d=parse(q.read(DOC));db={pid(p):p for p in d.iter(W+'p') if pid(p)}
  for v in ops:
   p=db[v['anchor']];assert sha(canon(p))==v['new_c14_sha'];ts=list(p.iter(W+'t'))
   for t,s,space in zip(ts,v['old_slots'],v['old_spaces']):
    t.text=s
    if space is None:t.attrib.pop(SPACE,None)
    else:t.set(SPACE,space)
   assert sha(canon(p))==v['old_c14_sha']
  assert sha(canon(d))==before_doc
 patch={'format':'native-text-slot-reverse-verified','base_recreated_sha256':sha(B.read_bytes()),'base_prior_candidate_sha256':R['candidate_sha256'],'candidate_sha256':sha(O.read_bytes()),'ops':ops,'outside_all_original_paragraphs_exact':True,'outside_top_nodes_exact':True,'notes_and_other_parts_exact':True,'canonical_inverse_exact':True}
 (D/'long-v4-scoped-slot-patch.json.gz').write_bytes(gzip.compress(json.dumps(patch,ensure_ascii=False).encode(),mtime=0))
 rep={**{k:v for k,v in patch.items() if k!='ops'},'changed':native,'rows':52,'unchanged_source_locks':len(R['source_checks']),'native_footnote_hosts_adjusted':[v['anchor'] for v in ops if v['note_ids']],'native_footnotes_unchanged':len(R['notes'])}
 (D/'long-v4-native-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print({k:v for k,v in rep.items() if not isinstance(v,(list,dict))})
