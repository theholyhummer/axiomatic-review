from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as C
import json,copy,hashlib,re,sys
D=Path(__file__).parent;src=Path(sys.argv[1]);out=D/'w17-18-native-insertion-pilot.docx';approved=set(json.load(open(sys.argv[2])));L=json.load(open(D/'w17-native-doctrine-ledger.json'));W,P,M=C.W,C.P,C.M;I=W+'id';SPACE='{http://www.w3.org/XML/1998/namespace}space';DOC='word/document.xml';FN='word/footnotes.xml';sha=lambda b:hashlib.sha256(b).hexdigest();sh=lambda b:sha(b.encode());canon=lambda n:E.tostring(n,method='c14n',exclusive=True);parse=lambda b:E.fromstring(b,parser=E.XMLParser(huge_tree=True))
entries=L['entries']
T={'heading':'499152EC','preamble':'4AD2C4C2','internal':'4AD2C4C2','formal_heading':'602F5681','definition':'0DC821F3','premise':'25D9994A','step':'0DED8081','objection':'4D4EC060','reply':'4D4EC060'}
for r in entries:
 r['template']=T.get(r['kind'], '045FC176' if r['text']=='التعريفات' else '358A543F' if r['text']=='المسلمات' else '602F5681')
 r['visible_text']=r['text'];r['batch']=r['signal'];r['footnotes']=r.get('footnotes',[])
req={r['id'] for r in entries}|{n['paraId'] for r in entries for n in r['footnotes']};assert req<=approved,'all exact visible texts including notes and structural headings need approval'
with ZipFile(src) as z:
 xml=z.read(DOC);fxml=z.read(FN);root=parse(xml);fn=parse(fxml);body=root.find(W+'body');paras=[p for p in root.iter(W+'p') if p.get(P)];by={p.get(P):p for p in paras};assert len(by)==len(paras)
 oldids=set(by)|{p.get(P) for p in fn.iter(W+'p') if p.get(P)};assert not oldids&req;assert len(req)==76
 originals=list(body);orig_hash=[sha(canon(n)) for n in originals];old_notes=list(fn);note_hash=[sha(canon(n)) for n in old_notes];old_refs=[n.get(I) for n in root.iter(W+'footnoteReference')];note_ids={n.get(I) for n in old_notes};mx=max(int(n) for n in note_ids if n is not None)
 note_tpl=next(n for n in reversed(old_notes) if n.get(I) not in ('-1','0') and len(n.findall(W+'p'))==1 and len(list(n.iter(W+'footnoteRef')))==1)
 ref_tpl=next(n for n in root.iter(W+'r') if n.find(W+'footnoteReference') is not None)
 ntpl=next(r for r in reversed(list(note_tpl.find(W+'p').findall(W+'r'))) if r.find(W+'t') is not None and (r.find(W+'t').text or '').strip())
 def strip_attrs(q):
  for k in list(q.attrib):
   if k.endswith('textId'):q.attrib.pop(k)
 def run(tpl,s):
  rs=[r for r in tpl.findall(W+'r') if r.find(W+'t') is not None and (r.find(W+'t').text or '').strip()];assert rs
  orig=next((r for r in rs if len((r.find(W+'t').text or '').strip())>4),rs[0]);r=E.Element(W+'r');rp=orig.find(W+'rPr');
  if rp is not None:r.append(copy.deepcopy(rp))
  if rp is None:rp=E.SubElement(r,W+'rPr')
  else:rp=r.find(W+'rPr')
  for k in ['rStyle','vertAlign']:
   for x in rp.findall(W+k):rp.remove(x)
  t=E.SubElement(r,W+'t');t.text=s
  if s.startswith(' ') or s.endswith(' '):t.set(SPACE,'preserve')
  return r
 notes=[];newp={};records=[];tables=[]
 def note(q,slot):
  global mx
  mx+=1;num=str(mx);r=copy.deepcopy(ref_tpl)
  for ch in list(r):
   if ch.tag not in (W+'rPr',W+'footnoteReference'):r.remove(ch)
  r.find(W+'footnoteReference').set(I,num);q.append(r)
  nn=copy.deepcopy(note_tpl);nn.set(I,num);pn=nn.find(W+'p');pn.set(P,slot['paraId']);strip_attrs(pn)
  for c in list(pn):
   if c.tag==W+'pPr' or c.find(W+'footnoteRef') is not None:continue
   pn.remove(c)
  rr=copy.deepcopy(ntpl)
  for c in list(rr):
   if c.tag not in (W+'rPr',W+'t'):rr.remove(c)
  t=rr.find(W+'t');t.text=slot['visible_text'];t.set(SPACE,'preserve');pn.append(rr);fn.append(nn)
  assert C.txt(pn)==slot['visible_text'];assert sh(C.txt(pn))==slot['sha256'];notes.append({'id':num,'paraId':slot['paraId'],'owner':q.get(P),'sha256':slot['sha256']})
 def mk(r):
  tpl=by[r['template']];q=copy.deepcopy(tpl);q.set(P,r['id']);strip_attrs(q)
  for ch in list(q):
   if ch.tag!=W+'pPr':q.remove(ch)
  pr=q.find(W+'pPr');assert pr is not None
  for k in ['sectPr','framePr','pBdr','numPr']:
   for x in pr.findall(W+k):pr.remove(x)
  if r['kind']=='heading':C.prop(pr,'keepNext',val=1);C.prop(pr,'keepLines',val=1)
  C.order(pr,C.PO);pos=0
  for slot in r['footnotes']:
   off=slot['offset'];assert pos<off<=len(r['visible_text']);q.append(run(tpl,r['visible_text'][pos:off]));note(q,slot);pos=off
  if pos<len(r['visible_text']):q.append(run(tpl,r['visible_text'][pos:]))
  assert C.txt(q)==r['visible_text'] and sh(C.txt(q))==r['sha256'];newp[r['id']]=q;records.append({'id':r['id'],'sha256':r['sha256'],'template':r['template'],'kind':r['kind'],'batch':r['batch'],'sequence':r['sequence']});return q
 right=by[L['boundary']['before_original']];left=by[L['boundary']['after_original']]
 assert right.getparent() is body and left.getparent() is body and body.index(right)==body.index(left)+1
 at=body.index(right)
 for i,r in enumerate(entries):body.insert(at+i,mk(r))
 for b in ['koons-pruss', 'ibn-sina-active-intellect']:
  group=[r for r in entries if r['signal']==b];ste=[r for r in group if r['kind']=='step'];assert len(ste)==10
  active=ste[:-1];depth={r['id']:r['depth'] for r in active};starts={r['id'] for r in active if r['opening']};sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'))
  table=C.make_grid(body,[newp[r['id']] for r in active],depth,starts,width);C.prop(table.find(W+'tblPr'),'tblCaption',val=f'W17_new_doctrine_{b}')
  C.text_format(newp[ste[-1]['id']])
  trs=table.findall(W+'tr');assert len(trs)==len(active)
  # A sibling model assumption opens a fresh inner rail; only outer rail spans the gap.
  for t,r in zip(trs,active):
   if r.get('branch_break_before'):
    gap=E.Element(W+'tr');pr=C.sub(gap,'trPr');C.sub(pr,'cantSplit');C.empty_cell(gap,240,active={'right'});C.empty_cell(gap,width-240,2);table.insert(table.index(t),gap)
  for row in trs:
   cells=row.findall(W+'tc');p=next(p for p in cells[-1].iter(W+'p') if p.get(P));k=p.get(P);assert len(cells)==depth[k]+1
   for i,c in enumerate(cells):
    got={E.QName(a).localname for a in c.find(W+'tcPr/'+W+'tcBorders') if a.get(W+'val')=='single'};want=({'right'} if i<len(cells)-1 else set())|({'bottom'} if i==len(cells)-1 and k in starts else set());assert got==want
  tables.append({'batch':b,'rows':len(active),'root_discharge':ste[-1]['id'],'depth':depth,'starts':sorted(starts),'sibling_branch_breaks':sum(bool(r.get('branch_break_before')) for r in active)})
 def pids(n):return {p.get(P) for p in n.iter(W+'p') if p.get(P)}
 gotold=[n for n in body if not pids(n)&req];assert [sha(canon(n)) for n in gotold]==orig_hash
 assert [sha(canon(n)) for n in list(fn)[:len(old_notes)]]==note_hash
 assert len(notes)==9;newrefs={n['id'] for n in notes};allrefs=[n.get(I) for n in root.iter(W+'footnoteReference')];assert [n for n in allrefs if n not in newrefs]==old_refs;assert all(allrefs.count(n)==1 for n in newrefs)
 pidslist=[p.get(P) for p in root.iter(W+'p') if p.get(P)];assert len(set(pidslist))==len(pidslist);assert all(C.txt(newp[r['id']])==r['visible_text'] for r in entries)
 y=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True);fy=E.tostring(fn,encoding='UTF-8',xml_declaration=True,standalone=True)
 with ZipFile(out,'w') as o:
  o.comment=z.comment
  for info in z.infolist():o.writestr(copy.copy(info),y if info.filename==DOC else fy if info.filename==FN else z.read(info.filename))
 with ZipFile(out) as o:
  assert o.testzip() is None and all(z.read(n)==o.read(n) for n in z.namelist() if n not in (DOC,FN))
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'native_insertions':len(entries),'new_notes':notes,'fitch_tables':tables,'records':records,'outside_original_nodes_canonical_exact':True,'outside_original_notes_canonical_exact':True,'other_parts_byte_exact':True,'status':'isolated native insertion pilot; full document Word visual check pending'};(D/'native-insertion-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print('insertions',len(entries),'notes',len(notes),'tables',len(tables))
