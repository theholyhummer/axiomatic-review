#!/usr/bin/env python3
"""Continuous RTL Fitch rails; no visible enclosing border; preserve proof text and anchors."""
import argparse, json, re, hashlib
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
SIDES=('top','left','bottom','right','insideH','insideV')
PO='pStyle keepNext keepLines pageBreakBefore framePr widowControl numPr suppressLineNumbers pBdr shd tabs suppressAutoHyphens kinsoku wordWrap overflowPunct topLinePunct autoSpaceDE autoSpaceDN bidi adjustRightInd snapToGrid spacing ind contextualSpacing mirrorIndents suppressOverlap jc textDirection textAlignment textboxTightWrap outlineLvl divId cnfStyle rPr sectPr pPrChange'.split()
TO='tblStyle tblpPr tblOverlap bidiVisual tblStyleRowBandSize tblStyleColBandSize tblW jc tblCellSpacing tblInd tblBorders shd tblLayout tblCellMar tblLook tblCaption tblDescription tblPrChange'.split()
CO='cnfStyle tcW gridSpan hMerge vMerge tcBorders shd noWrap tcMar textDirection tcFitText vAlign hideMark headers cellIns cellDel cellMerge tcPrChange'.split()
# Endpoints are exclusive. These are distinct alternatives in q23, not cumulative assumptions.
OVERRIDES={
'6C324A20':(25,[(2,25),(4,5),(5,9),(9,13),(11,12),(12,13),(13,17),(15,16),(16,17),(17,21),(19,20),(20,21),(21,25),(23,24),(24,25)]),
'73A65A71':(131,[(86,120),(88,91),(91,99),(93,94),(94,99),(99,103),(101,102),(102,103),(103,107),(105,106),(106,107),(107,111),(109,110),(110,111),(111,113),(113,116),(114,115),(115,116),(116,120),(121,129),(124,129),(126,129)]),
'740A5083':(188,[(135,181),(139,141),(157,159),(173,181),(175,176),(176,181),(177,178),(178,179),(179,180),(180,181),(182,188)])}
def sub(p,n,**a):return E.SubElement(p,W+n,{W+k:str(v) for k,v in a.items()})
def prop(p,n,**a):
 for x in p.findall(W+n):p.remove(x)
 return sub(p,n,**a)
def order(p,o):
 rank={W+n:i for i,n in enumerate(o)};p[:]=sorted(p,key=lambda x:rank.get(x.tag,len(rank)))
def txt(p):return ''.join(x.text or '' for x in p.iter() if x.tag in (W+'t',M+'t'))
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def borders(pr,n,active):
 b=prop(pr,n)
 for side in SIDES:
  if side in active:sub(b,side,val='single',sz=5,color='555555',space=0)
  else:sub(b,side,val='nil')
 return b
def margins(pr,n,left=0,right=0):
 m=prop(pr,n)
 for side,v in [('top',0),('left',left),('bottom',0),('right',right)]:sub(m,side,w=v,type='dxa')
def table_format(tp):
 borders(tp,'tblBorders',set());prop(tp,'tblCellSpacing',w=0,type='dxa');margins(tp,'tblCellMar');prop(tp,'tblLook',val='0000',firstRow=0,lastRow=0,firstColumn=0,lastColumn=0,noHBand=1,noVBand=1);order(tp,TO)
def cell_format(tc,active,textcell=False):
 cp=tc.find(W+'tcPr');assert cp is not None
 borders(cp,'tcBorders',active);margins(cp,'tcMar',0,90 if textcell else 0);prop(cp,'vAlign',val='top');order(cp,CO)
def text_format(p):
 pr=p.find(W+'pPr')
 if pr is None:pr=E.Element(W+'pPr');p.insert(0,pr)
 for x in pr.findall(W+'pBdr'):pr.remove(x)
 prop(pr,'bidi',val=1);prop(pr,'jc',val='center');prop(pr,'ind',left=0,right=0,firstLine=0);prop(pr,'spacing',before=0,after=0,line=280,lineRule='auto');prop(pr,'contextualSpacing',val=0);order(pr,PO)
def signature(r):return [(p.get(P),txt(p)) for p in r.iter(W+'p') if p.get(P) or txt(p)]
def repair_qabli(root,qa):
 qmap={g['first_anchor']:g['intervals'] for g in qa['groups']} if isinstance(qa,dict) else dict(qa);seen=set();rows=opens=0
 for t in root.iter(W+'tbl'):
  if cap(t)!='QabliFitch':continue
  ids=[p.get(P) for p in t.iter(W+'p') if p.get(P)];key=ids[0];assert key in qmap;seen.add(key);table_format(t.find(W+'tblPr'))
  for tr in t.findall(W+'tr'):
   cs=tr.findall(W+'tc');n=int(re.match(r'^\s*(\d+)',txt(cs[0]))[1]);active=[(a,b) for a,b in qmap[key] if a<=n<b];assert len(active)==len(cs)-2,(key,n,len(active),len(cs)-2)
   opening=any(a==n for a,b in active);rows+=1;opens+=opening
   for i,c in enumerate(cs):
    sides={'right'} if 0<i<len(cs)-1 else set()
    if opening and i==len(cs)-1:sides.add('bottom')
    cell_format(c,sides,i==len(cs)-1)
    if i==len(cs)-1:
     for p in c.findall(W+'p'):text_format(p)
 assert seen==set(qmap),(len(seen),len(qmap));return len(seen),rows,opens
def empty_cell(tr,width,span=1,p=None,active=()):
 tc=sub(tr,'tc');cp=sub(tc,'tcPr');sub(cp,'tcW',w=width,type='dxa')
 if span>1:sub(cp,'gridSpan',val=span)
 cell_format(tc,set(active),p is not None)
 if p is not None:tc.append(p)
 else:
  ep=sub(tc,'p');pr=sub(ep,'pPr');sub(pr,'spacing',before=0,after=0,line=20,lineRule='exact');rp=sub(pr,'rPr');sub(rp,'sz',val=2);sub(rp,'szCs',val=2)
 return tc
def make_grid(body,group,depth,starts,width):
 maxd=max(depth[p.get(P)] for p in group);rail=240;assert width-maxd*rail>=width//2,(group[0].get(P),maxd,width)
 t=E.Element(W+'tbl');tp=sub(t,'tblPr');sub(tp,'bidiVisual',val=1);sub(tp,'tblW',w=width,type='dxa');sub(tp,'jc',val='right');sub(tp,'tblInd',w=0,type='dxa');sub(tp,'tblLayout',type='fixed');sub(tp,'tblCaption',val='MainFitchContinuous');table_format(tp)
 grid=sub(t,'tblGrid')
 for w in [rail]*maxd+[width-maxd*rail]:sub(grid,'gridCol',w=w)
 at=body.index(group[0]);body.insert(at,t)
 for p in group:
  k=p.get(P);d=depth[k];opening=k in starts;tr=sub(t,'tr');trpr=sub(tr,'trPr');sub(trpr,'cantSplit')
  for level in range(d):empty_cell(tr,rail,active={'right'})
  text_format(p);empty_cell(tr,width-d*rail,maxd-d+1,p,{'bottom'} if opening else set())
 return t
def repair_chapter(root,ca):
 body=root.find(W+'body');by={p.get(P):p for p in body if p.tag==W+'p'};starts=set(ca['scope_start_pids']);members=set(ca['scope_member_pids']);assert starts<=members and members<=by.keys()
 depth={k:int(by[k].find(W+'pPr/'+W+'ind').get(W+'right'))//300 for k in members};assert min(depth.values())>0
 for anchor,(last,iv) in OVERRIDES.items():
  p=by[anchor];i=body.index(p);first=int(re.match(r'^\s*(\d+)',txt(p))[1])
  for n in range(first,last+1):
   p=body[i+n-first];assert p.tag==W+'p' and int(re.match(r'^\s*(\d+)',txt(p))[1])==n,(anchor,n);k=p.get(P)
   active=[(a,b) for a,b in iv if a<=n<b];starts.discard(k);members.discard(k);depth.pop(k,None)
   if active:
    members.add(k);depth[k]=len(active)
    if any(a==n for a,b in active):starts.add(k)
 assert max(depth.values())<=6,('excessive scope nesting',max(depth.values()))
 # use chapter's actual section width (the main book has uniform A4 text area)
 sec=body.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar');width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
 groups=[];g=[]
 for p in list(body):
  if p.tag==W+'p' and p.get(P) in members:g.append(p)
  elif g:groups.append(g);g=[]
 if g:groups.append(g)
 for g in groups:make_grid(body,g,depth,starts,width)
 # Root rows restored by the scope corrections must not retain stale border/indent.
 for k in set(ca['scope_member_pids'])-members:text_format(by[k])
 # Independently verify each emitted row has exactly its active rails and one assumption rule.
 checked=set()
 for t in body.findall(W+'tbl'):
  if cap(t)!='MainFitchContinuous':continue
  for tr in t.findall(W+'tr'):
   cs=tr.findall(W+'tc');p=next(p for p in cs[-1].iter(W+'p') if p.get(P));k=p.get(P);assert k not in checked;checked.add(k)
   assert len(cs)-1==depth[k]
   for j,c in enumerate(cs):
    edges={E.QName(e).localname for e in c.find(W+'tcPr/'+W+'tcBorders') if e.get(W+'val')=='single'}
    wanted=({'right'} if j<len(cs)-1 else set()) | ({'bottom'} if k in starts and j==len(cs)-1 else set());assert edges==wanted,(k,j,edges,wanted)
 assert checked==members
 return {'chapter_scope_groups':len(groups),'chapter_scope_rows':len(members),'chapter_assumption_rules':len(starts),'max_depth':max(depth.values()),'corrected_scope_groups':list(OVERRIDES),'scope_start_pids':sorted(starts),'scope_depth_by_pid':depth}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--qabli-audit',type=Path,required=True);ap.add_argument('--chapter-audit',type=Path,required=True);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 with ZipFile(a.input) as z:
  r=E.fromstring(z.read('word/document.xml'));before=signature(r);qa=json.loads(a.qabli_audit.read_text());ca=json.loads(a.chapter_audit.read_text());protected=any(cap(t)=='QabliExhaustiveDivision' for t in r.iter(W+'tbl'));protected_propositions=any(cap(t)=='PropositionExhaustiveDivision' for t in r.iter(W+'tbl'))
  if protected:
   nt=sum(1 for t in r.iter(W+'tbl') if cap(t)=='QabliFitch');nr=sum(len(t.findall(W+'tr')) for t in r.iter(W+'tbl') if cap(t)=='QabliFitch');no=0
  else:nt,nr,no=repair_qabli(r,qa)
  if protected_propositions:
   report={'chapter_scope_groups':ca.get('proof_groups',0),'chapter_scope_rows':ca.get('formatted_steps',0),'chapter_assumption_rules':len(ca.get('scope_start_pids',[])),'max_depth':max(ca.get('scope_depth_by_pid',{}).values(),default=0),'corrected_scope_groups':list(OVERRIDES),'scope_start_pids':ca.get('scope_start_pids',[]),'scope_depth_by_pid':ca.get('scope_depth_by_pid',{}),'proposition_exhaustive_layout_protected':True}
  else:
   report=repair_chapter(r,ca)
  assert signature(r)==before,'proof text or anchor changed'
  report.update(qabli_tables=nt,qabli_rows=nr,qabli_assumption_rules=no,qabli_exhaustive_layout_protected=protected,proposition_exhaustive_layout_protected=protected_propositions,visible_text_and_anchors_preserved=True,closed_fitch_boxes=0)
  with ZipFile(a.output,'w') as out:
   out.comment=z.comment
   for info in z.infolist():out.writestr(copy(info),E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True) if info.filename=='word/document.xml' else z.read(info.filename))
  with ZipFile(a.output) as out:assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!='word/document.xml')
 report['output_sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest();a.report.write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if not isinstance(v,(list,dict))})
if __name__=='__main__':main()
