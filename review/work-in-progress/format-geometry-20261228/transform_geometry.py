#!/usr/bin/env python3
"""Reference-driven native Word geometry only. Never changes content or logical grid/rail topology.
CLI: source.docx reference.docx output.docx [--report report.json].
Exact reference grids for matching geometric archetypes; bounded proportional fallback; diagnostic inherited mismatches.
No new arrows in this core pass (separate optional pilot); no media or relationships edited."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from collections import Counter,defaultdict
from fractions import Fraction
import argparse,copy,hashlib,json,re
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}'
DRAW='{http://schemas.openxmlformats.org/drawingml/2006/main}'
D='word/document.xml'; h=lambda b:hashlib.sha256(b).hexdigest()
q=lambda s:W+s
get=lambda e,k:e.get(q(k))if e is not None else None
num=lambda e,k,default=0:int(get(e,k))if get(e,k)and re.fullmatch(r'-?\d+',get(e,k)) else default
local=lambda x:E.QName(x).localname
ratio=Fraction(7734,10466)
def rounded(x):return int(x+Fraction(1,2)) if x>=0 else -rounded(-x)
def allocate(old,target):
 total=sum(old);assert total>0 and target>=len(old)
 exact=[Fraction(x*target,total)for x in old];floor=[max(1,x.numerator//x.denominator)for x in exact];left=target-sum(floor)
 for j in sorted(range(len(old)),key=lambda j:exact[j]-floor[j],reverse=True)[:left]:floor[j]+=1
 assert sum(floor)==target;return tuple(floor)
def cap(t):return get(t.find(q('tblPr')+'/'+q('tblCaption')),'val')or ''
def fam(c):
 if re.search('DivisionConnector',c):return 'connector'
 if re.search('ExhaustiveDivision|DivisionContinuationPair',c):return 'split'
 if re.search('DivisionBranchProof|DivisionContinuationProof',c):return 'branch'
 if 'Fitch' in c or c.startswith(('FITRA','PHYS','HUS','SPINOZA','Qarian','Ibn')):return 'fitch'
 return c
def grid(t):
 g=t.find(q('tblGrid'))
 return tuple(num(x,'w')for x in g.findall(q('gridCol')))if g is not None else ()
def firstid(t):
 return next((x.get(A)for x in t.iter(q('p'))if x.get(A)),None)
def context(t):
 x=t
 while x.getparent()is not None:
  prev=x.getprevious()
  while prev is not None:
   k=firstid(prev)
   if k:return k
   prev=prev.getprevious()
  x=x.getparent()
 return None
def pr(t):return t.find(q('tblPr'))
def margin(node,k):
 return num(node.find(q(k))if node is not None else None,'w')
def cell_inner(tc):
 if tc is None:return None,None
 p=tc.find(q('tcPr'));w=p.find(q('tcW'))if p is not None else None
 if get(w,'type')!='dxa' or num(w,'w')<=0:return None,None
 cm=p.find(q('tcMar'));pt=next(tc.iterancestors(q('tbl')),None);tm=pr(pt).find(q('tblCellMar'))if pt is not None and pr(pt)is not None else None
 left=margin(cm,'left') if cm is not None and cm.find(q('left'))is not None else margin(tm,'left')
 right=margin(cm,'right') if cm is not None and cm.find(q('right'))is not None else margin(tm,'right')
 return num(w,'w'),max(1,num(w,'w')-left-right)
def semantic_digest(root):
 # Exact invariant digest of all tags/text/attributes outside allowed width geometry.
 # Width attrs are allowed only in explicit grid/table/cell width nodes; no borders/rails excluded.
 s=hashlib.sha256()
 for e in root.iter():
  if not isinstance(e.tag,str):continue
  attrs=dict(e.attrib)
  if e.tag in {q('gridCol'),q('tblW'),q('tcW'),q('tblInd'),q('wBefore'),q('wAfter')}:attrs.pop(q('w'),None)
  if e.tag==q('tblpPr'):
   for k in ('tblpX','leftFromText','rightFromText'):attrs.pop(q(k),None)
  # Drawing scaling is limited to w:drawing nodes and their extent/position attrs; blip/IDs and all other attrs included.
  if e.tag in {WP+'extent',DRAW+'ext'} and any(x.tag==q('drawing')for x in e.iterancestors()):
   attrs.pop('cx',None);attrs.pop('cy',None)
  s.update(json.dumps((e.tag,sorted(attrs.items()),e.text,e.tail,len(e)),ensure_ascii=False,separators=(',',':')).encode())
 return s.hexdigest()
def core(src,ref,out,report):
 with ZipFile(ref)as refz:
  rr=E.fromstring(refz.read(D));rtype=defaultdict(Counter);named=defaultdict(Counter);drawref={}
  for t in rr.iter(q('tbl')):
   g=grid(t)
   if g and min(g)>0:
    rtype[(fam(cap(t)),len(g))][g]+=1;named[(cap(t),len(g))][g]+=1
  for dr in rr.iter(q('drawing')):
   d=next((x for x in dr if x.tag in [WP+'anchor',WP+'inline']),None)
   if d is not None:
    e=d.find(WP+'extent');dp=d.find(WP+'docPr')
    if e is not None and dp is not None:drawref[dp.get('name')]=(int(e.get('cx')),int(e.get('cy')))
 del rr
 with ZipFile(src)as z:
  raw=z.read(D);root=E.fromstring(raw);before=semantic_digest(root);tables=[];holds=[];width_changes=Counter();matched=Counter();drawings=[]
  for t in root.iter(q('tbl')):
   old=grid(t);p=pr(t);tw=p.find(q('tblW'))if p is not None else None
   if not old or min(old)<=0:holds.append({'caption':cap(t),'anchor':firstid(t),'reason':'invalid/missing source grid'});continue
   c=cap(t);family=fam(c);anchor=firstid(t) or context(t);xc=next(t.iterancestors(q('tc')),None);outer,inner=cell_inner(xc)
   desired=rounded(Fraction(sum(old))*ratio)
   expected=allocate(old,max(len(old),desired));candidates=named.get((c,len(old)),Counter())+rtype.get((family,len(old)),Counter())
   if family in ('fitch','connector','branch','split'): candidates+=rtype.get(('fitch',len(old)),Counter()) if family=='fitch'else Counter()
   # Reference exact archetype requires agreement to rounding tolerance; matched width is not inferred solely from caption.
   best=None
   if candidates:
    best=min(candidates,key=lambda g:(sum(abs(i-j)for i,j in zip(g,expected)),max(abs(i-j)for i,j in zip(g,expected)),-candidates[g],g))
    if max(abs(i-j)for i,j in zip(best,expected))>3 or abs(sum(best)-desired)>3:best=None
   if best is not None and (outer is None or sum(best)<=outer):
    new=best;mode='reference_exact'
    if inner is not None and sum(new)>inner:holds.append({'caption':c,'anchor':anchor,'reason':'reference archetype exceeds effective cell inner width; bounded by outer cell; inspect visual','grid':list(new),'inner':inner,'outer':outer})
   else:
    limit=inner if inner is not None else 7766
    new=allocate(old,max(len(old),min(desired,limit)));mode='scaled_bounded'
   factor=Fraction(sum(new),sum(old))
   for el,v in zip(t.find(q('tblGrid')).findall(q('gridCol')),new):el.set(q('w'),str(v))
   if get(tw,'type')=='dxa':
    oldtw=num(tw,'w')
    newtw=sum(new)if abs(oldtw-sum(old))<=3 else min(sum(new),max(1,rounded(Fraction(oldtw)*factor)))
    tw.set(q('w'),str(newtw))
   ind=p.find(q('tblInd'))if p is not None else None
   if get(ind,'type')=='dxa' and num(ind,'w')!=0:ind.set(q('w'),str(rounded(Fraction(num(ind,'w'))*factor)))
   fl=p.find(q('tblpPr'))if p is not None else None
   if fl is not None:
    for k in ('tblpX','leftFromText','rightFromText'):
     if get(fl,k)and re.fullmatch(r'-?\d+',get(fl,k)):fl.set(q(k),str(rounded(Fraction(num(fl,k))*factor)))
   mismatch=0;row_over=0;cell_mismatch=0
   for tr in t.findall(q('tr')):
    trp=tr.find(q('trPr'));pos=num(trp.find(q('gridBefore'))if trp is not None else None,'val');after=num(trp.find(q('gridAfter'))if trp is not None else None,'val')
    for tag in ('wBefore','wAfter'):
     el=trp.find(q(tag))if trp is not None else None
     if get(el,'type')=='dxa':el.set(q('w'),str(rounded(Fraction(num(el,'w'))*factor)))
    row_cells=[]
    for tc in tr.findall(q('tc')):
     tcp=tc.find(q('tcPr'));cw=tcp.find(q('tcW'))if tcp is not None else None
     span=num(tcp.find(q('gridSpan'))if tcp is not None else None,'val',1);span=max(1,span)
     oldsum=sum(old[pos:pos+span]);newsum=sum(new[pos:pos+span])
     if get(cw,'type')=='dxa':
      v=num(cw,'w')
      if abs(v-oldsum)<=3 and pos+span<=len(old):nv=newsum
      else:
       nv=max(1,rounded(Fraction(v)*factor));cell_mismatch+=1
      cw.set(q('w'),str(nv));row_cells.append((cw,nv))
     pos+=span
    if pos+after!=len(old):mismatch+=1
    row_sum=sum(v for _,v in row_cells)
    if row_sum>sum(new)+len(row_cells):
     # Actual old row widths may differ from nominal grid, but preserve relative cell widths and cap physical overflow.
     alloc=allocate([v for _,v in row_cells],sum(new))
     for (el,_),v in zip(row_cells,alloc):el.set(q('w'),str(v))
     row_over+=1
   if mismatch or cell_mismatch or row_over:holds.append({'caption':c,'anchor':anchor,'reason':'inherited row/grid discrepancy; actual widths scaled without altering span/merge/rail shape','row_span_mismatch':mismatch,'cell_width_mismatch':cell_mismatch,'bounded_overflow_rows':row_over})
   width_changes[(old,new)]+=1;matched[mode]+=1
   tables.append({'caption':c,'anchor':anchor,'mode':mode,'old_grid':old,'new_grid':new,'parent_cell_width':outer,'parent_inner_width':inner})
  # Preserve the reference drawings exactly when title/caption name and dimensions match.
  for dr in root.iter(q('drawing')):
   d=next((x for x in dr if x.tag in [WP+'anchor',WP+'inline']),None)
   if d is None:continue
   e=d.find(WP+'extent');dp=d.find(WP+'docPr')
   if e is None or dp is None:continue
   name=dp.get('name');old=(int(e.get('cx')),int(e.get('cy')))
   if name in drawref:
    target=drawref[name];mode='reference_exact'
    if old!=target and Fraction(old[0],old[1])!=Fraction(target[0],target[1]):
     target=old;mode='reference_aspect_disagrees_hold'
   else:
    # Bound truly new drawings to current text width/cell; keep aspect. Cover keeps page fill.
    parent=next(dr.iterancestors(q('tc')),None);outer,inner=cell_inner(parent)
    mx=(inner if inner is not None else 7766)*635
    k=min(Fraction(1),Fraction(mx,old[0]));target=(rounded(Fraction(old[0])*k),rounded(Fraction(old[1])*k));mode='bounded_aspect'
   if target!=old:
    e.set('cx',str(target[0]));e.set('cy',str(target[1]))
    for x in d.iter(DRAW+'ext'):
     if x.get('cx') and x.get('cy') and (int(x.get('cx')),int(x.get('cy')))==old:x.set('cx',str(target[0]));x.set('cy',str(target[1]))
   drawings.append({'name':name,'old_emu':old,'new_emu':target,'mode':mode})
  after=semantic_digest(root);assert before==after,(before,after)
  x=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  assert h(raw)!=h(x)
  with ZipFile(out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),x if i.filename==D else z.read(i.filename))
  with ZipFile(out)as w:assert w.testzip()is None and all(z.read(k)==w.read(k)for k in z.namelist()if k!=D)
  final={'source_sha':h(src.read_bytes()),'reference_sha':h(ref.read_bytes()),'candidate_sha':h(out.read_bytes()),'document_sha_before':h(raw),'document_sha_after':h(x),'semantic_invariant':before,'exact_other_zip_members':True,'tables':len(tables),'mode_counts':dict(matched),'drawings':drawings,'holds':holds,'table_records':tables,'top_grid_mapping':[[list(k[0]),list(k[1]),v]for k,v in width_changes.most_common(40)]}
  report.write_text(json.dumps(final,ensure_ascii=False,indent=1));print(json.dumps({k:v for k,v in final.items()if k not in {'holds','table_records','top_grid_mapping'}},ensure_ascii=False));print('holds',len(holds))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('reference',type=Path);p.add_argument('output',type=Path);p.add_argument('--report',type=Path);a=p.parse_args();assert a.source.resolve()!=a.output.resolve() and not a.output.exists();core(a.source,a.reference,a.output,a.report or a.output.with_suffix('.geometry.json'))
