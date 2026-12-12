#!/usr/bin/env python3
"""Centered RTL Fitch geometry; first connections through Wasl 5."""
import argparse,json,re,hashlib
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as f
W,P=f.W,f.P
CAP='WaslFitchContinuous'
MAP={
'034A8FD5':[(1,15),(8,15)],'15CE69C9':[(17,26)],'5D9DE9F9':[],
'387F0589':[(5,10),(11,15)],'361E8D57':[(20,25)],'6FEF2589':[(34,37)],'6FC837EA':[(42,47)],'25055F74':[(53,57)],'58861DF1':[(63,67)],'6BBF8346':[],'025E4158':[(78,82),(83,85)],'4AACF600':[(86,91)],
'187A835F':[(2,14)],'6AF17D4F':[],
'69CAD7D4':[(1,16),(13,16)],'15683523':[(21,41),(23,41),(25,41),(28,41),(31,40),(32,35),(36,39),(41,50),(44,49),(46,49)],
'4001949B':[],'57D147E9':[(12,23),(24,31)],'3064CB34':[(33,35),(39,45),(46,52)],'016EE3EB':[(53,58),(59,64),(65,70)],'462B824E':[(71,80),(81,86)],'2B15157D':[(87,95)],'6BAF2E53':[(96,103)],'5E297198':[],
'3631DB82':[(4,13),(6,13),(9,13)],'0C9AE09B':[(17,19),(25,27),(27,29)],
'6EC0A2A6':[(9,15),(11,13)],'517CCD08':[(4,7)],'38927176':[(9,14),(11,14),(15,19)],'2247ECFC':[(23,25)],
'04D9194E':[],'56183BF4':[],'16BEE150':[(13,17),(18,22)],'44C881F4':[],'28E67F82':[(46,53)],'43548719':[(54,60)],'5188662A':[(61,66)],'399707DE':[(67,78),(79,84)],'39555FD2':[(85,90),(91,96),(97,101)],'4649E483':[(102,108)],'1DD05A5A':[(109,113)],'20279D41':[]}
NUMBER=re.compile(r'^\s*(\d+)(?:[.)،:]\s*|\s+)(.*)',re.S)
def number(p):
 m=NUMBER.match(f.txt(p));return int(m[1]) if m else None
def idx(body,k):return next(i for i,x in enumerate(body) if any(p.get(P)==k for p in x.iter(W+'p')))
def center(p):
 pr=p.find(W+'pPr')
 if pr is None:pr=E.Element(W+'pPr');p.insert(0,pr)
 f.prop(pr,'bidi',val=1);f.prop(pr,'jc',val='center');f.prop(pr,'ind',left=0,right=0,firstLine=0);f.order(pr,f.PO)
def edges(cell):return {E.QName(x).localname for x in cell.find(W+'tcPr/'+W+'tcBorders') if x.get(W+'val')=='single'}
def top_child(body,p):
 x=p
 while x.getparent() is not body:x=x.getparent()
 return x
def semantic_paragraphs(x):
 if x.tag==W+'p':
  return [x] if number(x) is not None else []
 if x.tag==W+'tbl' and f.cap(x)=='EarlyFitchContinuous':
  return [p for p in x.iter(W+'p') if p.get(P) and number(p) is not None]
 return []
def logical_group(body,anchor,by):
 """Read a numbered proof continuously across protected EarlyFitch carriers.

 The early carrier owns its row geometry but its anchored source paragraphs
 remain members of the surrounding semantic number sequence.  Later extension
 may therefore validate intervals across the carrier while adding rails only
 to source paragraphs that are still direct body children.
 """
 p0=by[anchor];top=top_child(body,p0);at=body.index(top);expected=number(p0);out=[];first=True
 for x in list(body)[at:]:
  ps=semantic_paragraphs(x)
  if not ps:
   if out:break
   continue
  if first and x is top and top.tag==W+'tbl':
   j=next(i for i,p in enumerate(ps) if p.get(P)==anchor);ps=ps[j:]
  first=False
  protected=x.tag==W+'tbl' and f.cap(x)=='EarlyFitchContinuous'
  for p in ps:
   n=number(p)
   if anchor=='187A835F' and n is not None and n>=14:return out
   if n!=expected:return out
   out.append((p,protected));expected+=1
 return out
def run(root):
 b=root.find(W+'body')
 # Rebuild only the invisible Wasl carrier; never unwrap authored tables.
 for t in list(b):
  if t.tag!=W+'tbl' or f.cap(t)!=CAP:continue
  i=b.index(t)
  for tr in t.findall(W+'tr'):
   cs=tr.findall(W+'tc');ps=cs[-1].findall(W+'p')
   assert len(ps)==1 and ps[0].get(P)
   b.insert(i,ps[0]);i+=1
  b.remove(t)
 start=idx(b,'18849105');end=idx(b,'5461C651')
 by={p.get(P):p for p in b.iter(W+'p') if p.get(P)}
 protected_early=set()
 logical_groups=0
 changed=0
 for x in list(b)[start:end]:
  if x.tag==W+'tbl' and f.cap(x) not in ('QabliFitch','MainFitchContinuous'):continue
  for p in x.iter(W+'p'):
   if not f.txt(p).strip():continue
   jc=p.find(W+'pPr/'+W+'jc')
   if jc is not None and jc.get(W+'val') in ('right','left','start','end','both'):center(p);changed+=1
 for t in b.iter(W+'tbl'):
  if f.cap(t) not in ('QabliFitch','MainFitchContinuous'):continue
  for tr in t.findall(W+'tr'):
   for p in tr.findall(W+'tc')[-1].findall(W+'p'):
    if f.txt(p).strip():center(p)
 depth={};starts=set()
 for key,iv in MAP.items():
  gp=logical_group(b,key,by);assert gp,('empty Fitch group',key);logical_groups+=1
  ns={number(p) for p,_ in gp}
  for a,z in iv:
   assert a in ns and z-1 in ns and a<z,(key,a,z,sorted(ns))
   for c0,d0 in iv:assert not(a<c0<z<d0),(key,a,z,c0,d0)
  for p,protected in gp:
   n=number(p);k=p.get(P);active=[(a,z) for a,z in iv if a<=n<z]
   if protected:
    protected_early.add(k)
    continue
   if active:
    depth[k]=len(active)
    if any(a==n for a,z in active):starts.add(k)
 assert max(depth.values(),default=0)<=6
 sec=b.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar');width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
 groups=[];g=[]
 for x in list(b):
  if x.tag==W+'p' and x.get(P) in depth:g.append(x)
  elif g:groups.append(g);g=[]
 if g:groups.append(g)
 for g in groups:
  t=f.make_grid(b,g,depth,starts,width);t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
  for p in g:center(p)
 checked=set()
 for t in b.findall(W+'tbl'):
  if f.cap(t) not in ('QabliFitch','MainFitchContinuous',CAP):continue
  assert all(e.get(W+'val')=='nil' for e in t.find(W+'tblPr/'+W+'tblBorders'))
  for tr in t.findall(W+'tr'):
   cs=tr.findall(W+'tc');p=next((p for p in cs[-1].iter(W+'p') if p.get(P)),None)
   if p is None:continue
   assert p.find(W+'pPr/'+W+'jc').get(W+'val')=='center'
   k=p.get(P)
   if k not in depth:continue
   checked.add(k);assert len(cs)-1==depth[k]
   for j,c in enumerate(cs):assert edges(c)==(({'right'} if j<len(cs)-1 else set())|({'bottom'} if j==len(cs)-1 and k in starts else set()))
 assert checked==set(depth)
 return dict(centered_paragraphs=changed,extension_groups=len(groups),logical_map_groups=logical_groups,extension_scope_steps=len(depth),extension_assumption_rules=len(starts),extension_scope_depth=max(depth.values(),default=0),connection_end='5',scope_intervals=MAP,scope_depth_by_pid=depth,scope_start_pids=sorted(starts),protected_early_scope_rows=sorted(protected_early),protected_early_scope_count=len(protected_early))
def main():
 ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 with ZipFile(a.input) as z:
  r=E.fromstring(z.read('word/document.xml'));before=f.signature(r);report=run(r);assert before==f.signature(r),'changed text or anchors';report['text_and_anchor_preserved']=True
  with ZipFile(a.output,'w') as out:
   out.comment=z.comment
   for info in z.infolist():out.writestr(copy(info),E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True) if info.filename=='word/document.xml' else z.read(info.filename))
  with ZipFile(a.output) as out:assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!='word/document.xml')
 report['sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest();a.report.write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if not isinstance(v,(dict,list))})
if __name__=='__main__':main()
