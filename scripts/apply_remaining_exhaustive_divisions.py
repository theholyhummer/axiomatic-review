#!/usr/bin/env python3
import argparse, hashlib, json, re, unicodedata
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PID=W14+'paraId'
SIDES=('top','left','bottom','right','insideH','insideV')
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
TARGET_CAPS={'EarlyFitchContinuous','WaslFitchThroughTen','WaslFitchTenToTwenty','WaslFitchTwentyToThirtyFive','ChapterTwoHalfFitch','ObligationFitch','EthicsFitch'}
SKIP_PIDS=set()
# Authorial divisions in these rows are ternary/multibranch, fully compressed
# into one prose row, or were falsely matched to a later subproof by the
# generic detector. They remain linear by construction.
FORCE_LINEAR_PIDS={
 '025B54D6','0377A339','6FED1ED0','5D89FDEC','11DF2F6A',
 '2E4B59FB','01C8FE31','1F47D282','10348DA5','3470A4E1',
 '14DC4A2B','032C2F79',

}
# A parallel split is held inside one native Word table row. Keep only short
# branch regions in that representation; longer proofs remain linear so Word
# and LibreOffice never paginate an oversized nested row into rail-only pages.
PAGE_SAFE_MAX_REGION_ROWS=10
MANUAL={
 '2615DAB4':(11,14,None),
 '7FA3F794':(37,38,None),
 '39120E03':(28,29,None),
 '48FB87A2':(15,16,17),
 '38D49714':(16,17,19),
 '2B9511C0':(63,64,None),
 '4F00D3A8':(23,25,None),
 '226BB4C3':(17,18,19),
 '2ADEE208':(39,40,41),
 '1021C73C':(46,47,48),
 '2DC8EE83':(7,10,None),
 '111F77C0':(25,27,28),
 '09D68268':(34,35,36,True),
 '40401937':(40,41,None,False),
 '038E911D':(71,72,None,False),
 '29690CEB':(88,89,None,False),
 '46CD6717':(111,112,None,False),
 '4EFFEDF4':(15,16,19,True),
 '7224D9AA':(24,25,29,True),
 '5BAB52B9':(73,74,None,False),
 '62868829':(90,91,96,True),
 '3003D06E':(108,109,None,False),
 '25C6D5BB':(3,4,16,True),
 '7836C8BB':(33,34,35,True),
 '66258F13':(45,46,49,True),
 '0E3AD3CE':(8,9,None,False),
 '6765EC24':(10,11,14,True),
 '2787DD6A':(37,38,39,False),
 '54EBDEB2':(40,41,None,False),
 '78C43245':(63,64,65,True),
 '47A8A428':(99,100,None,False),
 '55DBFD47':(106,107,None,False),
 '5D270097':(111,112,None,False),
 '5B8BE13F':(6,7,8,True),
 '167BBCEE':(129,130,131,True),
 '22032681':(134,135,136,False),
 '0571D60A':(143,149,None,False),
 '64E4F673':(146,147,148,True),
 '03D1AA7E':(166,168,169,False),
 '76BA15FA':(11,13,15,True),

 '5DB879AE':(11,12,13,True),
 '0DD1A450':(58,59,60,False),
 '6F12CB2D':(67,68,71,False),
 '34517200':(17,18,20,True),
 '43B57654':(44,45,50,True),
 '666B21D0':(63,64,69,True),
 '60A087D4':(16,17,18,False),
 '03C69636':(46,47,52,True),
 '2E15EE9D':(73,74,76,True),
 '52486754':(84,85,86,True),
 '36783825':(105,106,107,False),
 '5CDB23E6':(108,109,None,False),
 '15161A42':(120,121,122,True),
 '1EE78980':(81,82,83,False),
 '79A37CB9':(5,6,7,True),
 '66E8D4E3':(60,61,62,False),
 '3ADAD092':(30,31,32,True),
 '41453424':(83,84,85,True),
 '5DBDC864':(4,5,7,True),
 '39D362B1':(11,12,14,True),
 '0D0BB31C':(19,20,22,True),
 '687F9C6D':(34,35,41,True),
 '6FFD1C8B':(50,52,53,True),
 '16C42FD1':(58,60,68,True),
 '6F40AD02':(47,48,None,False),
 '0854D765':(60,61,None,False),
 '67C3DA57':(72,73,None,False),
 '7A8D204D':(4,5,7,True),
 '6072ED38':(10,11,14,True),
 '2B91E2D0':(27,28,30,True),
 '7DE6EEF6':(33,36,40,True),
 '7DF53989':(43,44,50,True),
 '20715D91':(58,59,60,True),
 '32CF8FA3':(66,67,69,True),
 '13A36466':(72,73,79,True),
 '2C7B8D2A':(107,108,111,True),
 '09F95407':(121,122,124,True),
 '64116810':(129,136,138,True),
 '2E46BE1B':(152,155,159,True),
 '4FAE336A':(173,174,176,True),
 '2AC33196':(12,13,14,True),
 '72108CC7':(19,20,24,True),
 '18A71A1C':(27,28,29,True),
 '45E5B65E':(44,45,46,True),
 '1698E12D':(59,60,61,True),
 '67C57247':(65,66,67,True),
 '435C4925':(72,73,75,True),
 '79CB41B6':(92,93,98,True),
 '5406569F':(62,63,65,True),
 '75E511BE':(105,106,107,True),
 '4D19D72B':(129,130,132,True),

}
def sub(p,n,**a): return E.SubElement(p,W+n,{W+k:str(v) for k,v in a.items()})
def txt(x): return ''.join((n.text or '') for n in x.iter() if n.tag in (W+'t',M+'t'))
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption'); return x.get(W+'val','') if x is not None else ''
CONTINUATION_GEOMETRY_CAPS=('ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof')
def owned_by_target_table(t):
 p=t.getparent()
 while p is not None:
  if p.tag==W+'tbl' and cap(p) in TARGET_CAPS:return True
  p=p.getparent()
 return False
def unmanaged_continuation_geometry(root):
 return {name:sum(1 for t in root.iter(W+'tbl') if cap(t)==name and not owned_by_target_table(t))
         for name in CONTINUATION_GEOMETRY_CAPS}
def norm(s):
 s=''.join(ch for ch in unicodedata.normalize('NFD',s) if unicodedata.category(ch)!='Mn')
 return s.translate(str.maketrans({'أ':'ا','إ':'ا','آ':'ا','ٱ':'ا','ى':'ي','ؤ':'و','ئ':'ي'}))
def strip_step(s): return re.sub(r'^\s*[0-9٠-٩۰-۹]+\s*[.)،:]?\s*','',s)
def ntext(s): return norm(strip_step(s)).strip()
def ensure(x,n):
 e=x.find(W+n)
 if e is None:e=sub(x,n)
 return e
def edges(tc):
 b=tc.find(W+'tcPr/'+W+'tcBorders')
 return {E.QName(x).localname for x in b if x.get(W+'val')=='single'} if b is not None else set()
def borders(tc,active=(),color='555555',sz=5):
 pr=ensure(tc,'tcPr');old=pr.find(W+'tcBorders')
 if old is not None:pr.remove(old)
 b=sub(pr,'tcBorders')
 for side in SIDES:
  e=sub(b,side,val='single' if side in active else 'nil')
  if side in active:e.set(W+'sz',str(sz));e.set(W+'color',color);e.set(W+'space','0')
def width_cell(tc,w,span=None):
 pr=ensure(tc,'tcPr');x=pr.find(W+'tcW')
 if x is None:x=sub(pr,'tcW')
 x.set(W+'w',str(int(w)));x.set(W+'type','dxa')
 gs=pr.find(W+'gridSpan')
 if span and span>1:
  if gs is None:gs=sub(pr,'gridSpan')
  gs.set(W+'val',str(span))
 elif gs is not None:pr.remove(gs)
def tiny_p(tc,h=8):
 p=sub(tc,'p');pr=sub(p,'pPr');sub(pr,'spacing',before=0,after=0,line=h,lineRule='exact')
 r=sub(p,'r');rp=sub(r,'rPr');sub(rp,'sz',val=2);sub(rp,'szCs',val=2);sub(r,'t').text=''
def table(width,cols,caption=None,bidi=False):
 t=E.Element(W+'tbl');pr=sub(t,'tblPr')
 if bidi:sub(pr,'bidiVisual',val=1)
 sub(pr,'tblW',w=width,type='dxa');sub(pr,'jc',val='center');sub(pr,'tblCellSpacing',w=0,type='dxa');sub(pr,'tblInd',w=0,type='dxa')
 b=sub(pr,'tblBorders')
 for s in SIDES:sub(b,s,val='nil')
 sub(pr,'tblLayout',type='fixed');m=sub(pr,'tblCellMar')
 for s in ('top','left','bottom','right'):sub(m,s,w=0,type='dxa')
 sub(pr,'tblLook',val='0000',firstRow=0,lastRow=0,firstColumn=0,lastColumn=0,noHBand=1,noVBand=1)
 if caption:sub(pr,'tblCaption',val=caption)
 g=sub(t,'tblGrid')
 for w in cols:sub(g,'gridCol',w=int(w))
 return t
def connector(width,top=True):
 q=width//4;cols=[q,q,q,width-3*q];t=table(width,cols,'ContinuationDivisionConnector')
 configs=[('trunk',180),('split',180)] if top else [('merge',180),('trunk',180)]
 for kind,h in configs:
  tr=sub(t,'tr');rp=sub(tr,'trPr');sub(rp,'trHeight',val=h,hRule='exact')
  for i,w in enumerate(cols):
   tc=sub(tr,'tc');width_cell(tc,w);active=set()
   if kind=='trunk' and i==1:active.add('right')
   if kind=='split':
    if i in (1,2):active.add('top')
    if i in (0,2):active.add('right')
   if kind=='merge':
    if i in (1,2):active.add('bottom')
    if i in (0,2):active.add('right')
   borders(tc,active);tiny_p(tc)
 return t
def row_number(tr):
 cs=tr.findall(W+'tc')
 if not cs:return None
 for c in cs:
  raw=txt(c).strip()
  if re.fullmatch(r'[0-9٠-٩۰-۹]+',raw):return int(raw.translate(DIG))
 for c in (cs[0],cs[-1]):
  m=re.match(r'^\s*([0-9٠-٩۰-۹]+)\b',txt(c))
  if m:return int(m.group(1).translate(DIG))
 return None
def row_text(tr):
 cs=tr.findall(W+'tc');return txt(cs[-1]).strip() if cs else ''
def row_pid(tr):
 cs=tr.findall(W+'tc')
 if not cs:return None
 for p in cs[-1].iter(W+'p'):
  if p.get(PID):return p.get(PID)
 return None
def rows(t):
 out=[]
 for tr in t.findall(W+'tr'):
  cs=tr.findall(W+'tc')
  if not cs:continue
  out.append({'tr':tr,'n':row_number(tr),'text':row_text(tr),'pid':row_pid(tr),'depth':max(0,len(cs)-2),'opening':'bottom' in edges(cs[-1])})
 return out
def binary_lexical(s):
 n=' '+ntext(s)+' ';pref=len(re.findall(r'\b(?:واما|فاما)\b',n));ors=len(re.findall(r'\bاو\b',n));ams=len(re.findall(r'\bام\b',n));first=bool(re.search(r'\bاما\b',n))
 if ams>1:return False
 if pref==1:return True
 if pref>1:return False
 if first:return ors==1
 if any(k in n for k in ('حصر','تقسيم','ينقسم','نفصل','جهتين','صورتين','شقين')):
  if ors==1:return True
  if ('بين' in n and ('وسلب' in n or 'وخلو' in n or 'وبين' in n)) and ors<=1:return True
 return False
def explicit_candidate(r):
 if r['pid'] in MANUAL:return True
 n=ntext(r['text'])
 return any(k in n for k in ('حصر','تقسيم','ينقسم','نفصل','جهتين','صورتين','شقين')) and binary_lexical(r['text'])
def case_start(s):
 n=ntext(s)
 return bool(re.match(r'^(?:(?:ان|اذا|فان|فاذا|وان|واذا)\b|(?:اما|فاما|واما)\b|(?:في|وفي|ففي|على|وعلى)\s+(?:القسم|الشق|الوجه|الفرع|الاول|الثاني)\b|\(?[ابجدهوزحطيكلمنسعفصقرشتثخذضظغ]\)?\s*[.)،:])',n))
def synthesis(s):
 n=ntext(s);phrases=('في القسمين','في الشقين','في الوجهين','في الفرعين','في الحالتين','كلاهما','صورتي الاعتراض','في صورتي')
 return any(x in n for x in phrases) or bool(re.match(r'^(?:فثبت|فثبتت|فيثبت|فيسقط|فينتج|فترد|فكلا|فالنتيجه|فالحاصل|اذن\b|وعليه\b|وبذلك\b|فتكون|فيكون)',n))
def structure(rs,pi):
 p=rs[pi];d=p['depth']
 if p['pid'] in MANUAL:
  spec=MANUAL[p['pid']]
  sa,sb,se=spec[:3];merge=spec[3] if len(spec)>3 else se is not None
  def after(step,start):
   return next((i for i in range(start+1,len(rs)) if rs[i]['n']==step),None)
  a=after(sa,pi)
  if a is None:return None
  b=after(sb,a)
  if b is None:return None
  e=after(se,b) if se is not None else len(rs)
  if e is None or not(pi<a<b<e):return None
  if any(x['depth']<d for x in rs[a:e]):return None
  return {'kind':'manual_verified','a':a,'b':b,'e':e,'merge':merge}
 if not binary_lexical(p['text']):return None
 scope_end=len(rs)
 for j in range(pi+1,len(rs)):
  if rs[j]['depth']<d:scope_end=j;break
 sib=[j for j in range(pi+1,scope_end) if rs[j]['depth']==d+1 and rs[j]['opening']]
 if len(sib)==2:
  a,b=sib;e=scope_end
  for j in range(b+1,scope_end):
   if rs[j]['depth']<=d:e=j;break
  if a<b<e:return {'kind':'scoped_openings','a':a,'b':b,'e':e,'merge':e<len(rs)}
 starts=[j for j in range(pi+1,scope_end) if case_start(rs[j]['text'])]
 direct=[j for j in starts if rs[j]['depth']==d+1]
 if direct:
  a=direct[0];common=None
  for j in range(a+1,len(rs)):
   if rs[j]['depth']<=d:common=j;break
  region_end=common if common is not None else scope_end
  cases=[j for j in direct if a<=j<region_end]
  if len(cases)==2:return {'kind':'depth_cases','a':cases[0],'b':cases[1],'e':region_end,'merge':common is not None}
 same=[j for j in starts if rs[j]['depth']==d and j<=pi+12]
 if len(same)>=2:
  a,b=same[0],same[1];third=same[2] if len(same)>=3 else None;e=None
  for j in range(b+1,min(len(rs),b+16)):
   if third is not None and j>=third:break
   if rs[j]['depth']<d or (rs[j]['depth']==d and synthesis(rs[j]['text'])):e=j;break
  if e is not None:return {'kind':'same_depth','a':a,'b':b,'e':e,'merge':True}
  if third is None:return {'kind':'same_depth','a':a,'b':b,'e':len(rs),'merge':False}
 return None
def resize_proof(t,width):
 rs=rows(t);maxd=max((r['depth'] for r in rs),default=0);num=max(220,min(360,width//12));rail=120
 if width-num-maxd*rail<1500:rail=max(70,(width-num-1500)//max(1,maxd))
 g=t.find(W+'tblGrid')
 if g is not None:t.remove(g)
 g=E.Element(W+'tblGrid');t.insert(t.index(t.find(W+'tblPr'))+1,g)
 for w in [num]+[rail]*maxd+[width-num-maxd*rail]:sub(g,'gridCol',w=w)
 tw=t.find(W+'tblPr/'+W+'tblW');tw.set(W+'w',str(width));tw.set(W+'type','dxa')
 for r in rs:
  cs=r['tr'].findall(W+'tc');d=r['depth'];width_cell(cs[0],num)
  for i in range(d):width_cell(cs[1+i],rail)
  width_cell(cs[-1],width-num-d*rail,span=maxd-d+1)
def rebase(sl,parent_depth,width):
 t=table(width,[width],'ContinuationDivisionBranchProof',bidi=True)
 for r in sl:
  tr=deepcopy(r['tr']);cs=tr.findall(W+'tc')
  if len(cs)<2+parent_depth:raise ValueError('branch row shallower than parent')
  for _ in range(parent_depth):cs=tr.findall(W+'tc');tr.remove(cs[1])
  t.append(tr)
 resize_proof(t,width);return t
def parallel_metrics(rs,st,parent_depth):
 b1=rs[st['a']:st['b']];b2=rs[st['b']:st['e']]
 return {
  'region_rows':st['e']-st['a'],
  'branch1_rows':len(b1),
  'branch2_rows':len(b2),
  'max_branch_rows':max(len(b1),len(b2)),
  'max_relative_depth':max([x['depth']-parent_depth for x in b1+b2] or [0]),
 }
def branch_row(t,rs,pi,st,width):
 d=rs[pi]['depth'];grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')];maxd=len(grid)-2;content=sum(grid[1+d:])
 tr=E.Element(W+'tr');rp=sub(tr,'trPr');sub(rp,'cantSplit');num=sub(tr,'tc');width_cell(num,grid[0]);borders(num);tiny_p(num)
 for k in range(d):tc=sub(tr,'tc');width_cell(tc,grid[1+k]);borders(tc,{'right'});tiny_p(tc)
 tc=sub(tr,'tc');width_cell(tc,content,span=maxd-d+1);borders(tc);tc.append(connector(content,True))
 half=content//2;bt=table(content,[half,content-half],'ContinuationExhaustiveDivision',bidi=True);br=sub(bt,'tr')
 for sl,w in zip([rs[st['a']:st['b']],rs[st['b']:st['e']]],[half,content-half]):
  c=sub(br,'tc');width_cell(c,w);borders(c);c.append(rebase(sl,d,w-120));tiny_p(c)
 tc.append(bt)
 if st['merge']:tc.append(connector(content,False))
 tiny_p(tc);return tr
def restore_parent_rails(tr,parent_depth,parent_grid):
 for level in range(parent_depth):
  tc=E.Element(W+'tc');width_cell(tc,parent_grid[1+level] if 1+level<len(parent_grid) else 120);borders(tc,{'right'});tiny_p(tc)
  cells=tr.findall(W+'tc');tr.insert(tr.index(cells[0])+1+level,tc)
 return tr
def strip_empty_fitch_shells(root):
 removed=[]
 for t in list(root.iter(W+'tbl')):
  cp=cap(t)
  if cp not in TARGET_CAPS or txt(t).strip():continue
  pids=[p.get(PID) for p in t.iter(W+'p') if p.get(PID)]
  maths=list(t.iter(M+'oMath'))
  if pids or maths:continue
  parent=t.getparent()
  if parent is None:continue
  removed.append({'caption':cp,'rows':len(t.findall(W+'tr'))})
  parent.remove(t)
 return removed
def strip_existing(root):
 restored=0
 for t in list(root.iter(W+'tbl')):
  if cap(t) not in TARGET_CAPS:continue
  grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')]
  for tr in list(t.findall(W+'tr')):
   cs=tr.findall(W+'tc')
   if not cs:continue
   div=next((nt for nt in cs[-1].iter(W+'tbl') if cap(nt)=='ContinuationExhaustiveDivision'),None)
   if div is None:continue
   pd=max(0,len(cs)-2);out=[];brow=div.find(W+'tr');bcells=brow.findall(W+'tc') if brow is not None else []
   if len(bcells)!=2:raise ValueError('division must have two branches')
   for bc in bcells:
    proof=next((nt for nt in bc.iter(W+'tbl') if cap(nt)=='ContinuationDivisionBranchProof'),None)
    if proof is None:raise ValueError('branch proof missing')
    for br in proof.findall(W+'tr'):out.append(restore_parent_rails(deepcopy(br),pd,grid))
   idx=t.index(tr);t.remove(tr)
   for off,br in enumerate(out):t.insert(idx+off,br)
   restored+=1
 return restored
def pstyle(p):
 x=p.find(W+'pPr/'+W+'pStyle')
 return x.get(W+'val','') if x is not None else ''
def target_tables(root):
 body=root.find(W+'body');kids=list(body);start=None;current='';out=[]
 for i,ch in enumerate(kids):
  if ch.tag==W+'p':
   q=txt(ch).strip()
   if start is None and pstyle(ch)=='Heading1' and q=='الباب الثاني':
    start=i;current=q;continue
   if start is not None and q and pstyle(ch).startswith('Heading'):
    current=q
   continue
  if start is not None and i>=start and ch.tag==W+'tbl' and cap(ch) in TARGET_CAPS:
   out.append((current,ch))
 if start is None:raise ValueError('post-proposition boundary الباب الثاني not found')
 return out
def signature(root):return [(p.get(PID),txt(p)) for p in root.iter(W+'p') if p.get(PID) or txt(p)]
def main():
 global SKIP_PIDS
 ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--proposition-report',type=Path,required=True);a=ap.parse_args()
 SKIP_PIDS={x['pid'] for x in json.loads(a.proposition_report.read_text(encoding='utf-8'))['formatted']}
 with ZipFile(a.input) as z:
  root=E.fromstring(z.read('word/document.xml'));empty_shells=strip_empty_fitch_shells(root);before=signature(root);unmanaged_before=unmanaged_continuation_geometry(root);restored=strip_existing(root);tables=target_tables(root);report={'range':'after-proposition-35-through-end-of-book','proof_tables':len(tables),'empty_fitch_shells_removed':empty_shells,'empty_fitch_shell_rows_removed':sum(x['rows'] for x in empty_shells),'existing_divisions_stripped':restored,'preserved_unmanaged_continuation_geometry':unmanaged_before,'formatted':[],'skipped':[]}
  for section,t in tables:
   rs=rows(t);tw=t.find(W+'tblPr/'+W+'tblW');width=int(tw.get(W+'w')) if tw is not None and (tw.get(W+'w') or '').isdigit() else 9000;cursor=0
   while True:
    rs=rows(t);found=None
    for pi in range(cursor,len(rs)):
     r=rs[pi]
     if r['n'] is None or r['pid'] in SKIP_PIDS:continue
     if r['pid'] in FORCE_LINEAR_PIDS:
      report['skipped'].append({'section':section,'caption':cap(t),'pid':r['pid'],'step':r['n'],'reason':'authorial_multibranch_or_inline_case_kept_linear','text':r['text']});continue
     if not explicit_candidate(r):continue
     st=structure(rs,pi)
     if st is None:
      report['skipped'].append({'section':section,'caption':cap(t),'pid':r['pid'],'step':r['n'],'reason':'no_verified_two_branch_geometry','text':r['text']});continue
     if not (pi<st['a']<st['b']<st['e']<=len(rs)) or any(x['n'] is None or x['depth']<r['depth'] for x in rs[st['a']:st['e']]):
      report['skipped'].append({'section':section,'caption':cap(t),'pid':r['pid'],'step':r['n'],'reason':'unsafe_branch_geometry','text':r['text']});continue
     metrics=parallel_metrics(rs,st,r['depth'])
     if metrics['region_rows']>PAGE_SAFE_MAX_REGION_ROWS:
      report['skipped'].append({'section':section,'caption':cap(t),'pid':r['pid'],'step':r['n'],'reason':'page_unsafe_parallel_branch_kept_linear','page_row_limit':PAGE_SAFE_MAX_REGION_ROWS,**metrics,'text':r['text']});continue
     grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')];content=sum(grid[1+r['depth']:] or [width])
     if content<5200:
      report['skipped'].append({'section':section,'caption':cap(t),'pid':r['pid'],'step':r['n'],'reason':'insufficient_width_for_two_readable_branches',**metrics,'text':r['text']});continue
     found=(pi,st,metrics);break
    if found is None:break
    pi,st,metrics=found;r=rs[pi];special=branch_row(t,rs,pi,st,width);target=rs[st['a']]['tr'];idx=t.index(target)
    for x in rs[st['a']:st['e']]:t.remove(x['tr'])
    t.insert(idx,special)
    report['formatted'].append({'section':section,'caption':cap(t),'pid':r['pid'],'step':r['n'],'kind':st['kind'],'merge':st['merge'],'branch1_first':rs[st['a']]['n'],'branch2_first':rs[st['b']]['n'],'common_step':rs[st['e']]['n'] if st['e']<len(rs) else None,'page_row_limit':PAGE_SAFE_MAX_REGION_ROWS,**metrics,'text':r['text']})
    nr=rows(t);cursor=next(i for i,x in enumerate(nr) if x['tr'] is special)+1
  formatted_pids={x['pid'] for x in report['formatted']};nested=[]
  for nt in root.iter(W+'tbl'):
   if cap(nt)!='ContinuationDivisionBranchProof':continue
   for rr in rows(nt):
    if rr['n'] is not None and rr['pid'] not in formatted_pids and rr['pid'] not in SKIP_PIDS and rr['pid'] not in FORCE_LINEAR_PIDS and explicit_candidate(rr):
     nested.append({'pid':rr['pid'],'step':rr['n'],'reason':'nested_inside_half_page_branch_kept_linear','text':rr['text']})
  report['nested_linear']=nested;report['nested_linear_count']=len(nested)
  unmanaged_after=unmanaged_continuation_geometry(root)
  if unmanaged_after!=unmanaged_before:raise AssertionError(('unmanaged continuation geometry changed',unmanaged_before,unmanaged_after))
  if signature(root)!=before:raise AssertionError('visible text or paraId order changed')
  xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  with ZipFile(a.output,'w') as out:
   for info in z.infolist():out.writestr(copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
 with ZipFile(a.output) as z:assert z.testzip() is None
 report['formatted_count']=len(report['formatted']);report['skipped_count']=len(report['skipped']);report['page_safe_max_region_rows']=PAGE_SAFE_MAX_REGION_ROWS;report['page_safe_linear_count']=sum(x.get('reason')=='page_unsafe_parallel_branch_kept_linear' for x in report['skipped']);report['by_caption']=dict(__import__('collections').Counter(x['caption'] for x in report['formatted']));report['visible_text_and_paraids_preserved']=True;report['output_sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest();a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:v for k,v in report.items() if k not in ('formatted','skipped')},ensure_ascii=False))
if __name__=='__main__':main()
