from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,hashlib,copy,sys,re
import continuous_fitch as C
D=Path(__file__).resolve().parent;src=Path(sys.argv[1]);out=Path(sys.argv[2]);W=C.W;P=C.P;DOC='word/document.xml';FN='word/footnotes.xml';I=W+'id';S='{http://www.w3.org/XML/1998/namespace}space';TID='{http://schemas.microsoft.com/office/word/2010/wordml}textId'
sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda n:E.tostring(n,method='c14n',exclusive=True)
z=ZipFile(src);r=E.fromstring(z.read(DOC));fn=E.fromstring(z.read(FN));body=r.find(W+'body');by={p.get(P):p for p in r.iter(W+'p') if p.get(P)}
allids=set(by)|{p.get(P) for p in fn.iter(W+'p') if p.get(P)};notes={int(n.get(I)) for n in fn.findall(W+'footnote')};fid=max(notes)+1
oldbody=canon(body);oldfn=canon(fn);changes=[];inserted=[];note_map=[]
def fresh(k):
 a=sha(('W17-18-reconciliation:'+k).encode())[:8].upper();assert a not in allids;allids.add(a);return a
def run(template,txt):
 q=E.Element(W+'r');rp=next((x.find(W+'rPr') for x in template.iter(W+'r') if x.find(W+'rPr') is not None),None)
 if rp is not None:q.append(copy.deepcopy(rp))
 t=E.SubElement(q,W+'t');t.set(S,'preserve');t.text=txt;return q
# exact narrow changes; preserve old geometry, pPr, non-text semantic children.
for e in json.loads((D/'reconciliation-drafts.json').read_text()):
 p=by[e['id']];assert C.txt(p)==e['old'],(e['id'],C.txt(p),e['old'])
 assert not list(p.iter(W+'footnoteReference'));assert not list(p.iter(C.M+'oMath'))
 old=copy.deepcopy(p)
 ts=list(p.iter(W+'t'));assert ts
 ts[0].text=e['B'];ts[0].set(S,'preserve')
 for t in ts[1:]:t.text=''
 assert C.txt(p)==e['B']
 changes.append((p,old,e))
# Note templates native. Reuse original note text format and body ref.
note_tpl=next(n for n in reversed(list(fn)) if n.get(I) not in ('-1','0') and len(n.findall(W+'p'))==1 and len(list(n.iter(W+'footnoteRef')))==1); ref_tpl=next(q for q in r.iter(W+'r') if q.find(W+'footnoteReference') is not None)
def note(p,text,key):
 global fid
 n=copy.deepcopy(note_tpl);n.set(I,str(fid));np=n.find(W+'p');np.set(P,fresh('note:'+key))
 ts=list(np.iter(W+'t'));assert ts;ts[0].text=' '+text;ts[0].set(S,'preserve')
 for t in ts[1:]:t.text=''
 fn.append(n);rr=copy.deepcopy(ref_tpl);rr.find(W+'footnoteReference').set(I,str(fid));p.append(rr)
 note_map.append({'note_id':fid,'paraId':np.get(P),'owner':p.get(P),'text':text});fid+=1
# Primary sources for actual commitments in doctrine. Existing preamble notes remain unchanged.
citations={
 ('Koons','ص١'):'كونز وبرس، الشكية ومبدأ السبب الكافي، Philosophical Studies 178 (2021)، §٢، مبدأ توزيع التفسير وصيغته المتفرعة عنه.',
 ('Koons','ص٢'):'المصدر نفسه، §٤، في التناظر المعرفي وبيان الشروط الأربعة لاختيار الصنف.',
 ('Koons','ص٣'):'المصدر نفسه، §٨، الصيغة المصححة للحساسية والسلامة بعد اعتراض أصالة المنشأ.',
 ('Ibn','ص١'):'ابن سينا، النفس من الشفاء، المقالة الخامسة، الفصل الخامس، تحقيق حسن حسن زاده الآملي، ص٣٢١.',
 ('Ibn','ص٢'):'المصدر نفسه، ص٣٢٢ في إعداد النفس والتمييز بين أثر الإعطاء وعين الصورة.',
 ('Ibn','ص٣'):'ابن سينا، النجاة، فصل الاستدلال بأحوال النفس الناطقة على وجود العقل الفعال، ص١٥٩.'
}
templates={'formal_heading':'602F5681','structural_heading':'602F5681','definition':'0DC821F3','premise':'25D9994A','step':'0DED8081','objection':'4D4EC060','reply':'4D4EC060'}
dest={'Koons':'F4B98900','Ibn':'97DCCD51'}
newlist=[]
newsteps={}
for i,line in enumerate((D/'internal-B.txt').read_text().splitlines(),1):
 group,role,text=line.split('|',2);tpl=by[templates[role]];p=E.Element(W+'p');p.set(P,fresh('new:'+str(i)));p.set(TID,'77777777');pr=copy.deepcopy(tpl.find(W+'pPr'));p.append(pr)
 for a in ['sectPr','framePr','pBdr','numPr']:
  for q in pr.findall(W+a):pr.remove(q)
 if role in ('formal_heading','structural_heading'):C.prop(pr,'keepNext',val=1)
 C.order(pr,C.PO);p.append(run(tpl,text))
 if role=='premise':
  key=(group,text.split(':')[0])
  if key in citations:note(p,citations[key],str(i))
 target=by[dest[group]];assert target.getparent() is body;target.addprevious(p);inserted.append(p)
 rec={'id':p.get(P),'group':group,'role':role,'text':text,'source_line':i};newlist.append(rec)
 if role=='step':newsteps[(group,int(text.split()[0]))]=p
sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
tables=[]
for group,nums in [('Koons',[1,2]),('Koons',[4,5]),('Ibn',[1,2]),('Ibn',[4,5])]:
 ps=[newsteps[(group,n)] for n in nums];ids=[p.get(P) for p in ps];t=C.make_grid(body,ps,{k:1 for k in ids},{ids[0]},width);C.prop(t.find(W+'tblPr'),'tblCaption',val=f'W17_inner_{group}_{nums[0]}')
 for p in ps:inserted.remove(p)
 inserted.append(t);tables.append({'group':group,'numbers':nums,'anchors':ids})
# For Word/LibreOffice interoperability, own inserted W17 note IDs are
# normalized to monotonic reference order. All pre-existing BASE note IDs
# (<=80) are preserved. Original 9 doctrine note identities by paraId and
# text remain, their numeric internal references are remapped reversibly.
own_ids={str(i) for i in range(81,96)}
refs=[q for q in r.iter(W+'footnoteReference') if q.get(I) in own_ids]
assert len(refs)==15 and len({q.get(I) for q in refs})==15
remap={q.get(I):str(81+j) for j,q in enumerate(refs)}
reverse={v:k for k,v in remap.items()}; assert len(reverse)==15
original_new_ids={str(x['note_id']) for x in note_map}
own_nodes=[n for n in fn if n.get(I) in own_ids]
assert len(own_nodes)==15
for q in refs:q.set(I,remap[q.get(I)])
for q in own_nodes:q.set(I,remap[q.get(I)])
# Own entries were appended after all base notes; replace same block
# in body-order. Restore old numeric order before inverse check.
for q in own_nodes:fn.remove(q)
for q in sorted(own_nodes,key=lambda n:int(n.get(I))):fn.append(q)
for q in note_map:q['note_id']=int(remap[str(q['note_id'])])
def xml(n):return E.tostring(n,encoding='UTF-8',xml_declaration=True,standalone=True)
with ZipFile(out,'w') as zo:
 for zi in z.infolist():zo.writestr(copy.deepcopy(zi),xml(r) if zi.filename==DOC else xml(fn) if zi.filename==FN else z.read(zi.filename))
with ZipFile(out) as zo:
 for q in z.namelist():
  if q not in (DOC,FN):assert z.read(q)==zo.read(q),q
# Reversible no deletion of old content, all outside exact.
for elem in inserted:elem.getparent().remove(elem)
for p,old,e in changes:p.getparent().replace(p,old)
for q in r.iter(W+'footnoteReference'):
 if q.get(I) in reverse:q.set(I,reverse[q.get(I)])
for q in list(fn):
 if q.get(I) in reverse:q.set(I,reverse[q.get(I)])
for n in list(fn):
 if n.get(I) in original_new_ids:fn.remove(n)
remaining_own=[n for n in fn if n.get(I) in own_ids]
for q in remaining_own:fn.remove(q)
for q in sorted(remaining_own,key=lambda n:int(n.get(I))):fn.append(q)
assert canon(body)==oldbody
assert canon(fn)==oldfn
report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'replacements':[e for _,_,e in changes],'insertions':newlist,'new_notes':note_map,'own_note_id_remap':remap,'tables':tables,'inverse_body_canonical_exact':True,'inverse_footnotes_canonical_exact':True,'other_zip_parts_byte_exact':True}
(D/'reconciliation-native.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(len(changes),len(newlist),len(note_map),len(tables),report['candidate_sha256'])
