#!/usr/bin/env python3
"""Apply isolated supplement to an independently verified full V7 native candidate.
Requires repository's continuous_fitch.py and actual V7 native report. No main write.
"""
import argparse, json, re, hashlib, copy, sys
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
p=argparse.ArgumentParser()
p.add_argument('--base',required=True);p.add_argument('--base-sha',required=True)
p.add_argument('--output',required=True);p.add_argument('--v7-report',required=True)
p.add_argument('--fitch-dir',required=True);p.add_argument('--version',choices=['first','second'],default='second')
a=p.parse_args()
sys.path.insert(0,a.fitch_dir);import continuous_fitch as C
W,A,M=C.W,C.P,C.M
I=W+'id';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';REL='{http://schemas.openxmlformats.org/package/2006/relationships}'
S='{http://www.w3.org/XML/1998/namespace}space'
D=Path(__file__).parent
read=lambda k:json.load(open(D/k))
src=read('unique-native-sources.json')
oldlocks=read('native-rebase-and-source-locks.json')['sources']
oldlocks.update(src['additionalSourceLocks'])
V=read('unique-body-two-versions.json')
for name in ['unique-objections-a-two-versions.json','unique-objections-b-two-versions.json']:
 if name.startswith('unique-objections-a'):V.append(['heading','ملحق اعتراضات الحد والبرهان','ملحق الاعتراضات'])
 for x in read(name):
  V.append(['objection',x[0],x[1],([x[4]] if x[4] else [])])
  V.append(['objection',x[2],x[3],[]])
version=1 if a.version=='first' else 2
sha=lambda b:hashlib.sha256(b).hexdigest()
def hfile(path):return sha(Path(path).read_bytes())
assert hfile(a.base)==a.base_sha
assert Path(a.base).resolve()!=Path(a.output).resolve()
assert not Path(a.output).exists()
DOC='word/document.xml';FN='word/footnotes.xml';FREL='word/_rels/footnotes.xml.rels'
def parse(b):return E.fromstring(b,parser=E.XMLParser(huge_tree=True))
def txt(n):return ''.join(t.text or '' for t in n.iter(W+'t'))
def canon(n):return E.tostring(n,method='c14n',exclusive=True)
def ids(n):return [x.get(A) for x in n.iter(W+'p') if x.get(A)]
with ZipFile(a.base) as z:
 d=parse(z.read(DOC)); f=parse(z.read(FN)); body=d.find(W+'body')
 rr=parse(z.read(FREL)) if FREL in z.namelist() else E.Element(REL+'Relationships',nsmap={None:REL[1:-1]})
 by={x.get(A):x for x in d.iter(W+'p') if x.get(A)}
 assert len(by)==len(ids(d))
 for k,h in oldlocks.items():assert k in by and sha(txt(by[k]).encode())==h,('source changed; reverify',k)
 # Verify actual prior V7 paragraphs, including any native split rows.
 v7=json.load(open(a.v7_report))
 assert len(v7['records'])>=268
 for rec in v7['records']:
  k=rec['anchor'];assert k in by and txt(by[k])==rec['text'],('prior V7 changed',k)
 for k in ['6FFE0033','55C030DE']:assert k in by
 def top(q):
  while q.getparent() is not body:q=q.getparent()
  return q
 l=top(by['6FFE0033']);r=top(by['55C030DE'])
 assert l is not r and body.index(l)<body.index(r)
 assert all(not txt(n).strip() for n in list(body)[body.index(l)+1:body.index(r)]), 'nonblank interposed'
 at=body.index(l)+1
 oldbody=[sha(canon(n)) for n in body];oldnotes=[sha(canon(n)) for n in f]
 oldrels=[sha(canon(n)) for n in rr]
 originalrefs=[x.get(I) for x in d.iter(W+'footnoteReference')]
 used=set(ids(d))|set(ids(f));newids=set();newnotes=set();newrels=set()
 noteid=max([int(n.get(I)) for n in f if n.get(I) is not None]+[0])
 template={'heading':'76E8A101','preamble':'76E8A102','definition':'23F6C0AF','proof':'2FE56671','objection':'76E100EF'}
 for k in template.values():assert k in by
 nrtemplate=next(x for x in d.iter(W+'r') if x.find(W+'footnoteReference') is not None)
 ftemplate=next(n for n in reversed(list(f)) if n.get(I) not in ('-1','0') and len(n.findall(W+'p'))==1 and len(list(n.iter(W+'footnoteRef')))==1)
 noterefs=[];records=[];proof={};newby={}
 def unique(i):
  k=f'7AB9{i:04X}'
  assert k not in used,('anchor collision',k);used.add(k);return k
 def clean(template_id,k):
  t=by[template_id];q=copy.deepcopy(t);q.set(A,k)
  for key in list(q.attrib):
   if key.endswith('textId'):q.attrib.pop(key)
  for ch in list(q):
   if ch.tag!=W+'pPr':q.remove(ch)
  pp=q.find(W+'pPr');assert pp is not None
  for prop in ['sectPr','framePr','pBdr','numPr']:
   for ch in pp.findall(W+prop):pp.remove(ch)
  return q,t
 def run(t,content):
  old=next(x for x in t.findall(W+'r') if x.find(W+'t') is not None and re.search('[\u0600-\u06ff]',x.find(W+'t').text or ''))
  r=E.Element(W+'r')
  if old.find(W+'rPr') is not None:r.append(copy.deepcopy(old.find(W+'rPr')))
  n=E.SubElement(r,W+'t');n.text=content;n.set(S,'preserve');return r
 def note(q,key,i):
  global noteid
  noteid+=1;nid=str(noteid);newnotes.add(nid)
  mark=copy.deepcopy(nrtemplate)
  for ch in list(mark):
   if ch.tag not in (W+'rPr',W+'footnoteReference'):mark.remove(ch)
  mark.find(W+'footnoteReference').set(I,nid);q.append(mark)
  n=copy.deepcopy(ftemplate);n.set(I,nid);pn=n.find(W+'p')
  aid=unique(0x8000+i);pn.set(A,aid)
  for k in list(pn.attrib):
   if k.endswith('textId'):pn.attrib.pop(k)
  for ch in list(pn):
   if ch.tag!=W+'pPr' and not list(ch.iter(W+'footnoteRef')):pn.remove(ch)
  label,url=src['sources'][key][version-1],src['sources'][key][2]
  rid='rIdIbnGenus'+nid;assert not any(x.get('Id')==rid for x in rr)
  rel=E.SubElement(rr,REL+'Relationship',Id=rid,Type=R[1:-1]+'/hyperlink',Target=url,TargetMode='External');newrels.add(rid)
  hyperlink=E.SubElement(pn,W+'hyperlink',{R+'id':rid})
  rrn=E.SubElement(hyperlink,W+'r');tt=E.SubElement(rrn,W+'t');tt.set(S,'preserve');tt.text=' '+label
  f.append(n);assert txt(pn).strip()==label
  noterefs.append({'anchor':q.get(A),'note_id':nid,'source':key,'note_anchor':aid,'text':label,'url':url,'sha256':sha(label.encode())})
 for i,v in enumerate(V,1):
  kind=v[0];content=v[version];notes=v[3] if len(v)>3 else []
  assert 'work طرفه' not in content and 'استوف aى' not in content
  k=unique(i);newids.add(k);q,t=clean(template[kind],k)
  # Footnotes follow their relevant source discussion. If multiple in this paragraph, insert distinct slots after first relevant sentence.
  if len(notes)==3 and notes==['AR1','AR2','AR3']:
   offsets=[]
   # selected paragraph's sources share adjacent clauses; keep exact punctuation visible.
   for phrase in (('بالذات،' if version==1 else 'الحمل الذاتي،'),('غير ضروري.' if version==1 else 'ضرورته،'),('ذلك الموضوع.' if version==1 else 'مجالين.')):
    pos=content.find(phrase);offsets.append(pos+len(phrase) if pos>=0 else len(content))
   offsets=sorted(offsets)
  else:offsets=[len(content)]*len(notes)
  last=0
  for key,off in zip(notes,offsets):
   if off>last:q.append(run(t,content[last:off]))
   note(q,key,len(noterefs));last=off
  if last<len(content):q.append(run(t,content[last:]))
  assert txt(q)==content
  body.insert(at+i-1,q);newby[k]=q
  rec={'anchor':k,'type':kind,'text':content,'sha256':sha(content.encode()),'first':v[1],'second':v[2]}
  if kind=='proof':
   m=re.match(r'([٠-٩]+) ',content);assert m
   step=int(m.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')));assert step not in proof
   proof[step]=q;rec['step']=step
  records.append(rec)
 assert sorted(proof)==list(range(1,20))
 width=int(body.find(W+'sectPr/'+W+'pgSz').get(W+'w'))-int(body.find(W+'sectPr/'+W+'pgMar').get(W+'left'))-int(body.find(W+'sectPr/'+W+'pgMar').get(W+'right'))
 tables=[]
 for steps,depths,starts in [([8],[1],[8]),([9,10,11],[1,2,2],[9,10,11]),([15,16],[1,1],[15]),([17,18],[1,1],[17])]:
  group=[proof[n] for n in steps];depth={proof[n].get(A):v for n,v in zip(steps,depths)}
  starts={proof[n].get(A) for n in starts};tab=C.make_grid(body,group,depth,starts,width)
  C.prop(tab.find(W+'tblPr'),'tblCaption',val='IbnGenusSupplement'+str(steps[0]))
  if steps==[9,10,11]:
   target=proof[11];tr=next(r for r in tab.findall(W+'tr') if target in list(r.iter(W+'p')))
   spacer=E.Element(W+'tr');pr=C.sub(spacer,'trPr');C.sub(pr,'cantSplit');C.empty_cell(spacer,240,active={'right'});C.empty_cell(spacer,width-240,2);tab.insert(tab.index(tr),spacer)
  tables.append({'steps':steps,'depth':depth,'starts':sorted(starts)})
 # Old XML outside inserted body and notes + relationships unchanged, inverse check at element level.
 assert [sha(canon(n)) for n in body if not set(ids(n))&newids]==oldbody
 assert [sha(canon(n)) for n in f if n.get(I) not in newnotes]==oldnotes
 assert [sha(canon(n)) for n in rr if n.get('Id') not in newrels]==oldrels
 refs=[x.get(I) for x in d.iter(W+'footnoteReference')]
 assert [x for x in refs if x not in newnotes]==originalrefs
 assert all(refs.count(x)==1 for x in newnotes)
 assert len(ids(d))==len(set(ids(d)))
 for rec in records:assert txt(newby[rec['anchor']])==rec['text']
 raw=lambda n:E.tostring(n,encoding='UTF-8',xml_declaration=True,standalone=True)
 with ZipFile(a.output,'w') as out:
  out.comment=z.comment
  for inf in z.infolist():out.writestr(copy.copy(inf),{DOC:raw(d),FN:raw(f),FREL:raw(rr)}.get(inf.filename,z.read(inf.filename)))
  if FREL not in z.namelist():out.writestr(FREL,raw(rr))
 with ZipFile(a.output) as out:
  assert out.testzip() is None
  assert all(z.read(k)==out.read(k) for k in z.namelist() if k not in (DOC,FN,FREL))
 report={'status':'native structural candidate only; manually verify visual, semantics, models','base_sha256':a.base_sha,'output_sha256':hfile(a.output),'old_xml_c14n_preserved':True,'note_bindings':noterefs,'paragraphs':records,'fitch_tables':tables,'v7_actual_records_verified':len(v7['records']),'source_locks_verified':oldlocks,'inserted_body_ids':sorted(newids),'inserted_note_ids':sorted(newnotes),'inserted_relationship_ids':sorted(newrels)}
 Path(a.output+'.report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
 # Both text versions include exact note formulations and whole paragraph texts, no truncation.
 inputs=[]
 for rec in records:
  for v in ['first','second']:inputs.append({'anchor':rec['anchor'],'version':v,'text':rec[v]})
 for rec in noterefs:
  for j,v in enumerate(['first','second']):inputs.append({'anchor':rec['note_anchor'],'version':v,'text':src['sources'][rec['source']][j]})
 Path(a.output+'.model-input.json').write_text(json.dumps(inputs,ensure_ascii=False,indent=2))
 print(json.dumps({k:v for k,v in report.items() if k not in ('paragraphs','note_bindings','fitch_tables')},ensure_ascii=False))
