from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import copy,json,hashlib,re
import continuous_fitch as C
D=Path(__file__).parent;src=D/'w47-native-base.docx';out=D/'w47-native-game-candidate.docx';sha=lambda x:hashlib.sha256(x).hexdigest();W,P=C.W,C.P;DOC='word/document.xml';FN='word/footnotes.xml';W14='{http://schemas.microsoft.com/office/word/2010/wordml}';XML='{http://www.w3.org/XML/1998/namespace}'
sig=json.load(open(D/'w47-game-v2.json'));assert len(sig['rows'])==101
with ZipFile(src)as z:
 root=E.fromstring(z.read(DOC));notes=E.fromstring(z.read(FN));body=root.find(W+'body');before=E.tostring(root,method='c14n');note_before=E.tostring(notes,method='c14n');orig=C.signature(root);by={p.get(P):p for p in root.iter(W+'p')if p.get(P)};allids=set(by)|{p.get(P)for p in notes.iter(W+'p')if p.get(P)}
 def fresh(k):
  a=sha(('W47-game-v2:'+k).encode())[:8].upper();assert a not in allids;allids.add(a);return a
 # Flatten obsolete main W47 two-row reductio table: new W47 direct countermodel proof has no live assumption at steps 4/5.
 def top(p):
  while p.getparent()is not body:p=p.getparent()
  return p
 oldtbl=top(by['3770E2A9']);assert oldtbl is top(by['63120E6A'])and oldtbl.tag==W+'tbl';ix=body.index(oldtbl);saved=copy.deepcopy(oldtbl);oldps=[p for p in oldtbl.iter(W+'p')if p.get(P)];assert [p.get(P)for p in oldps]==['3770E2A9','63120E6A']
 body.remove(oldtbl)
 for j,p in enumerate(oldps):body.insert(ix+j,p);C.text_format(p)
 assert C.signature(root)==orig
 tm={'title':'73505216','preamble':'7BAFCCFE','heading':'1C932163','target':'4338968E','premise':'555C97CD','definition':'40033542','step':'270BF31E','section':'7A4C0019','objection':'7B963860','answer':'32572C0D'}
 oldnote=next(n for n in notes.findall(W+'footnote')if n.get(W+'id')=='1');oldp=oldnote.find(W+'p');fnref=next(r for r in root.iter(W+'r')if r.find(W+'footnoteReference')is not None);mark=next(r for r in oldp.iter(W+'r')if r.find(W+'footnoteRef')is not None);nrpr=next((r.find(W+'rPr')for r in oldp.iter(W+'r')if r.find(W+'t')is not None),None)
 existing={int(n.get(W+'id'))for n in notes.findall(W+'footnote')};assert not existing.intersection(range(4701,4706));fnid=4701;newnotes=[];added=[]
 latin=re.compile(r'[A-Za-z][A-Za-z0-9.,:;\-–() /–]*[A-Za-z0-9.)]')
 def one(p,t,rpr,ltr=False):
  if not t:return
  rr=E.SubElement(p,W+'r');rr.append(copy.deepcopy(rpr)if rpr is not None else E.Element(W+'rPr'));rp=rr.find(W+'rPr')
  if ltr:C.prop(rp,'rtl',val=0)
  tt=E.SubElement(rr,W+'t');tt.set(XML+'space','preserve');tt.text=('\u202a'+t+'\u202c')if ltr else t
 def runs(p,t,rpr):
  pos=0
  for m in latin.finditer(t):one(p,t[pos:m.start()],rpr);one(p,m[0],rpr,True);pos=m.end()
  one(p,t[pos:],rpr)
 def note(p,row,key):
  global fnid
  t=row['note']['text'];n=E.Element(W+'footnote');n.set(W+'id',str(fnid));np=E.SubElement(n,W+'p');np.set(P,fresh(key+':note'));np.set(W14+'textId','77777777')
  if oldp.find(W+'pPr')is not None:np.append(copy.deepcopy(oldp.find(W+'pPr')))
  np.append(copy.deepcopy(mark));runs(np,' '+t,nrpr);notes.append(n);rr=copy.deepcopy(fnref);rr.find(W+'footnoteReference').set(W+'id',str(fnid));p.append(rr)
  actual=C.txt(np);assert actual.replace('\u202a','').replace('\u202c','')==' '+t
  newnotes.append({'id':fnid,'paraId':np.get(P),'hostId':p.get(P),'text':actual,'sha256':sha(actual.encode())});fnid+=1
 def para(row,key):
  role=row['role'];tmp=by[tm[role]];p=E.Element(W+'p');p.set(P,fresh(key));p.set(W14+'textId','77777777');pr=copy.deepcopy(tmp.find(W+'pPr'));p.append(pr)
  for n in pr.findall(W+'pBdr'):pr.remove(n)
  if role in ('title','heading','section','objection','target'):C.prop(pr,'keepNext',val=1);C.order(pr,C.PO)
  if role=='step':C.text_format(p)
  rp=next((r.find(W+'rPr')for r in tmp.iter(W+'r')if r.find(W+'t')is not None),None);t=row['text'];nt=row.get('note')
  if nt:
   pre,post=t.split(nt['marker']);runs(p,pre,rp);note(p,row,key);runs(p,post,rp);t=pre+post
  else:runs(p,t,rp)
  actual=C.txt(p);assert actual.replace('\u202a','').replace('\u202c','')==t
  added.append({'id':p.get(P),'role':role,'text':actual,'sha256':sha(actual.encode()),'key':key});return p
 host=by[sig['insert_before']];assert by[sig['insert_after']].getnext()is host and host.getparent()is body
 ps=[para(row,f'game:{i:03d}')for i,row in enumerate(sig['rows'])];
 for p in ps:host.addprevious(p)
 intervals=[(5,6),(10,10),(18,18),(26,26),(31,31),(35,35),(38,41),(41,41)]
 depth={};opens=set()
 for row,p in zip(sig['rows'],ps):
  if row['role']!='step':continue
  n=int(re.match(r'^\d+',row['text'])[0]);active=[v for v in intervals if v[0]<=n<=v[1]];k=p.get(P)
  if active:depth[k]=len(active)
  if any(v[0]==n for v in active):opens.add(k)
 groups=[];g=[]
 for p in ps:
  if p.get(P)in depth:g.append(p)
  elif g:groups.append(g);g=[]
 if g:groups.append(g)
 sec=body.find(W+'sectPr');width=int(sec.find(W+'pgSz').get(W+'w'))-int(sec.find(W+'pgMar').get(W+'left'))-int(sec.find(W+'pgMar').get(W+'right'));tables=[]
 for g in groups:
  t=C.make_grid(body,g,depth,opens,width);C.prop(t.find(W+'tblPr'),'tblCaption',val='W47GameFitch_'+g[0].get(P));tables.append(t)
  for tr in t.findall(W+'tr'):
   cs=tr.findall(W+'tc');p=next(p for p in cs[-1].iter(W+'p')if p.get(P));k=p.get(P);assert len(cs)==depth[k]+1
   got=[[E.QName(n).localname for n in c.find(W+'tcPr/'+W+'tcBorders')if n.get(W+'val')=='single']for c in cs];assert got==[['right']]*depth[k]+[['bottom']if k in opens else []]
 new=[]
 for p in ps:
  n=top(p)
  if n not in new:new.append(n)
 qids={a['id']for a in added};assert [a for a in C.signature(root)if a[0]not in qids]==orig;assert len(newnotes)==5
 y=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True);fy=E.tostring(notes,encoding='UTF-8',xml_declaration=True,standalone=True)
 for n in new:body.remove(n)
 for p in oldps:body.remove(p)
 body.insert(ix,saved)
 for n in list(notes.findall(W+'footnote')):
  if int(n.get(W+'id'))in range(4701,4706):notes.remove(n)
 assert E.tostring(root,method='c14n')==before and E.tostring(notes,method='c14n')==note_before
 with ZipFile(out,'w')as o:
  o.comment=z.comment
  for n in z.infolist():o.writestr(copy.copy(n),y if n.filename==DOC else fy if n.filename==FN else z.read(n.filename))
 with ZipFile(out)as o:assert o.testzip()is None and all(z.read(n)==o.read(n)for n in z.namelist()if n not in (DOC,FN))
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'new_paragraphs':added,'new_footnotes':newnotes,'tables':len(groups),'rail_rows':len(depth),'opens':sorted(opens),'canonical_doc_notes_inverse':True,'untouched_members_exact':True,'old_W47_reductio_table_flattened':True};(D/'w47-game-insertion-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print(report['candidate_sha256'],len(added),len(newnotes),len(groups),len(depth),len(opens))
