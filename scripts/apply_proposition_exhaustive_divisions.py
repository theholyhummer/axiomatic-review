#!/usr/bin/env python3
import argparse, hashlib, json, re, unicodedata
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
ROOT=Path(__file__).resolve().parents[1]
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PID=W14+'paraId'
SIDES=('top','left','bottom','right','insideH','insideV')
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
TEXT_REPAIRS={
 '1021C73C':'٤٥ لنفرض أن حكم نفي الامتناع لا يثبت من التحقق. في عين الجهة التي تحقق فيها الموضوع لا يخلو الحكم من امتناع تحققه أو سلب هذا الامتناع لأن الطرفين نقيضان ولا ثالث بينهما بم٢. فإن امتنع كان الفرع أ وإن انتفى امتناعه كان الفرع ب. ولو فرض خارج عنهما لزم سلب النقيضين في جهة واحدة وهو خلف بم١.',
 '2DC8EE83':'٦ إذا دخل القيد في نفس اعتبار م دخول شرط فإن مضمونه المؤثر لا يخلو من ثبوت القيد أو سلبه لأنهما نقيضان في جهة الشرط ولا ثالث بينهما بم٢. أما مجرد النظر في القيد مع وقف الاختيار فلا ينعقد به شرط أصلا فيبقى خارج مورد هذه القسمة لا قسما ثالثا (٤ و٥ ت٣ وت٩ وت١٠).',
 '05089C6F':'١٧ إذا لوحظ القيد من حيث أثره في نفس أخذ م انحصر الأثر في ضمه أو رفعه بحسب القسمة المثبتة في ٦ لأن جهة الشرط لا تقبل ثالثا بين الثبوت والسلب بم٢. أما مجرد النظر مع وقف الاختيار فلا ينعقد به نوع اعتبار مشروط فلا يكون قسما ثالثا في هذه القسمة (٤ و٦ و١٥).',
 '111F77C0':'٢٤ ينحصر فحص فرض ٢٣ في الجهتين اللتين يثبت بهما ادعاء المنشئية هنا: جهة تعيين كيفية أخذ الموضوع في الذهن وجهة إحداث قوام الموضوع أو وجوده العيني. فإن أريد الأول اختبر بما ثبت في ٢٢ وإن أريد الثاني اختبر تغير القوام والوجود مع ثبات فعل الاعتبار. ولا تكون جهة ثالثة داخلة في هذا الحصر لأنها إن لم تتعلق بتعيين الأخذ ولا بإحداث القوام أو الوجود لم تكن مصداقا لدعوى المنشئية المفروضة في ٢٣ (٢٢ و٢٣ ت٢).',
 '09FB1899':'6 ينحصر الحكم في 1 من جهة امتناع السلب في أن يتضمن ربطا بين س والوجود أو أن يسلب عنه هذا الربط. وهذان نقيضان في عين الحكم والجهة فلا ثالث بينهما بم2 ولو فرض خارج عنهما لزم سلب النقيضين وهو خلف بم1.'
}
PAGE_BREAK_BEFORE={'2ADEE208'}
TABLE_PAGE_BREAK_BEFORE={'2ADEE208'}
PAGE_GUARD_FALLBACK_TEXT={
 '2ADEE208':'الانتزاع إما ينتج معنى الإمكان'
}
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
 '09FB1899':(7,8,None),
 '234BB563':(31,32,33),
 '7D5E59A3':(40,41,None),
 '3D0FCE4D':(33,34,None),
 '6F438E00':(50,51,52),
 '43DE5471':(13,14,15),
 '32D5328F':(58,62,None),
 '0DD02C54':(98,99,None),
 '3C10BA60':(111,113,None),
 '66BC5388':(119,120,None),
 '4A6FDE90':(125,126,None),
 '4247C0BC':(131,132,None),
 '409B2E53':(137,138,None),
 '679DCC5F':(143,144,None),
 '67BC4F06':(158,159,None),
 '0CE87051':(164,165,None),
 '39801F17':(170,171,172),
 '4F925236':(176,177,178),
 '1298E29E':(181,182,183),
 '7647800D':(186,187,188),
 '442CA700':(196,201,205),
 '3E88B780':(11,12,13),
 '1C397901':(15,16,17),
 '701C0F9F':(19,20,21),
 '69C4BD3D':(43,44,None),
 '75A92A63':(101,102,103),
 '41D7E3EA':(105,106,107),
 '03EEEC12':(109,110,111),
 '065C8419':(24,27,None),
 '3A69DEFC':(65,66,67),
 '69EFACE0':(106,107,108),
 '51AB666E':(111,112,113),
 '1CA9E8A4':(117,118,119),
 '1269D010':(122,123,124),
 '75A89BDE':(139,140,141),
 '7A84CB4F':(157,158,159),
 '79F49DBD':(23,24,26),
 '3052B54A':(40,41,43),
 '4C15CBA5':(46,47,48),
 '54A3A8EA':(51,52,53),
 '14B57EE7':(56,57,58),
 '365217DD':(61,62,63),
 '270427C0':(66,67,68),
 '5A958FF1':(71,72,74),
 '282C01AD':(77,78,79),
 '2207C5FE':(88,89,91),
 '52B430C7':(106,107,108),
}
def sub(p,n,**a): return E.SubElement(p,W+n,{W+k:str(v) for k,v in a.items()})
def txt(x): return ''.join((n.text or '') for n in x.iter() if n.tag in (W+'t',M+'t'))
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption'); return x.get(W+'val','') if x is not None else ''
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
 q=width//4;cols=[q,q,q,width-3*q];t=table(width,cols,'PropositionDivisionConnector')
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
def has_explicit_page_break(p):
 return p.tag==W+'p' and any(br.get(W+'type')=='page' for br in p.iter(W+'br'))
def apply_table_page_breaks(root):
 body=root.find(W+'body');guarded=[];children=list(body)
 for pid in TABLE_PAGE_BREAK_BEFORE:
  target=None;anchor=None
  # Legacy layouts sometimes carried the guarded step inside a proof table.
  for child in children:
   if child.tag==W+'tbl' and any(p.get(PID)==pid for p in child.iter(W+'p')):
    target=child;break
  # Current native layout keeps the branching step as a body paragraph and
  # places the connector/exhaustive-division tables immediately after it.
  # Resolve the step by stable paraId first and semantic text second then select
  # the first division-group table before any later substantive paragraph.
  if target is None:
   needle=PAGE_GUARD_FALLBACK_TEXT.get(pid)
   nneedle=norm(needle or '')
   keys=(norm('الانتزاع'),norm('الامكان'))
   # Stable identity always wins.  Semantic recovery is only a fallback when
   # the paragraph ID genuinely disappeared; otherwise a much earlier paragraph
   # containing the same vocabulary can steal the guard.
   anchor=next((child for child in children
                if child.tag==W+'p' and child.get(PID)==pid),None)
   if anchor is None and nneedle:
    anchor=next((child for child in children
                 if child.tag==W+'p' and nneedle in norm(txt(child))),None)
   if anchor is None:
    # Stable logical fallback: this guard belongs to proposition 20 step 38.
    # Paragraph ids and exact prose are allowed to change during canonical
    # regeneration, while proposition identity and local proof-step numbers
    # are invariants checked elsewhere.
    try:
     proof_tables,_=chapter_tables(root)
    except Exception:
     proof_tables=[]
    for unit,child in proof_tables:
     if unit!=20:continue
     rs=rows(child)
     if any(x['n']==38 for x in rs):
      anchor=child
      target=child
      break
   if anchor is not None:
    ai=children.index(anchor)
    candidate=None
    for child in children[ai+1:]:
     if child.tag==W+'tbl':
      caption=cap(child)
      if caption in {'PropositionDivisionConnector','PropositionExhaustiveDivision'}:
       if candidate is None:candidate=child
       if caption=='PropositionExhaustiveDivision':
        target=candidate
        break
      elif candidate is not None:
       break
     elif child.tag==W+'p' and txt(child).strip():
      break
  if target is None:raise ValueError('missing division table page guard '+pid)
  idx=body.index(target);prev=body[idx-1] if idx>0 else None
  if prev is None or not has_explicit_page_break(prev):
   p=E.Element(W+'p');r=sub(p,'r');sub(r,'br',type='page');body.insert(idx,p)
  guarded.append(pid)
 return guarded

def apply_page_guards(root):
 guarded=[]
 bypid={p.get(PID):p for p in root.iter(W+'p') if p.get(PID)}
 for pid in PAGE_BREAK_BEFORE:
  p=bypid.get(pid)
  if p is None:
   needle=PAGE_GUARD_FALLBACK_TEXT.get(pid)
   nneedle=norm(needle or '')
   keys=(norm('الانتزاع'),norm('الامكان'))
   p=next((q for q in root.iter(W+'p')
           if (nneedle and nneedle in norm(txt(q))) or
              all(k in norm(txt(q)) for k in keys)),None)
  if p is None:
   try:
    proof_tables,_=chapter_tables(root)
   except Exception:
    proof_tables=[]
   for unit,t in proof_tables:
    if unit!=20:continue
    r38=next((x for x in rows(t) if x['n']==38),None)
    if r38 is not None:
     ps=list(r38['tr'].iter(W+'p'))
     if ps:p=ps[-1]
    if p is not None:break
  if p is None:raise ValueError('missing page guard anchor '+pid)
  pr=p.find(W+'pPr')
  if pr is None:
   pr=E.Element(W+'pPr');p.insert(0,pr)
  if pr.find(W+'pageBreakBefore') is None:sub(pr,'pageBreakBefore')
  guarded.append(pid)
 return guarded

def apply_text_repairs(root):
 changed=[]
 bypid={p.get(PID):p for p in root.iter(W+'p') if p.get(PID)}
 for pid,new in TEXT_REPAIRS.items():
  p=bypid.get(pid)
  if p is None:raise ValueError('missing division text anchor '+pid)
  old=txt(p);was_changed=old!=new
  if was_changed:
   ts=p.findall('.//'+W+'t')
   if not ts:raise ValueError('division text has no text node '+pid)
   m=re.match(r'^\s*([0-9٠-٩۰-۹]+)\s+',new)
   if len(ts)>=2 and re.fullmatch(r'\s*[0-9٠-٩۰-۹]+\s*',ts[0].text or '') and m:
    prefix=m.group(0)
    ts[0].text=prefix
    ts[1].text=new[len(prefix):]
    for x in ts[2:]:x.text=''
   else:
    ts[0].text=new
    for x in ts[1:]:x.text=''
  if txt(p)!=new:raise AssertionError(('division text repair mismatch',pid,txt(p),new))
  changed.append({'pid':pid,'old_text':old,'new_text':new,'changed':was_changed})
 return changed

def binary_lexical(s):
 n=' '+ntext(s)+' ';pref=len(re.findall(r'\b(?:واما|فاما)\b',n));ors=len(re.findall(r'\bاو\b',n));ams=len(re.findall(r'\bام\b',n));first=bool(re.search(r'\bاما\b',n))
 if ams>1:return False
 if pref==1:return True
 if pref>1:return False
 if first:return ors==1
 if ('حصر' in n or 'تقسيم' in n or 'ينقسم' in n or 'نفصل' in n):
  if ors==1:return True
  if ('بين' in n and ('وسلب' in n or 'وخلو' in n or 'وبين' in n)) and ors<=1:return True
 return False
def explicit_candidate(r):
 if r['pid'] in MANUAL:return True
 n=ntext(r['text'])
 return ('حصر' in n or 'تقسيم' in n or 'ينقسم' in n or 'نفصل' in n) and binary_lexical(r['text'])
def case_start(s):
 n=ntext(s)
 return bool(re.match(r'^(?:ان|اذا|فان|فاذا|وان|واذا)\b',n) or re.match(r'^(?:في|وفي|ففي)\s+(?:القسم|الشق|الوجه|الفرع)\b',n))
def synthesis(s):
 n=ntext(s);phrases=('في القسمين','في الشقين','في الوجهين','في الفرعين','في الحالتين','كلاهما','صورتي الاعتراض','في صورتي')
 return any(x in n for x in phrases) or bool(re.match(r'^(?:فثبت|فثبتت|فيثبت|فيسقط|فينتج|فترد|فكلا|فالنتيجه|فالحاصل|اذن\b|وعليه\b|وبذلك\b|فتكون|فيكون)',n))
def structure(rs,pi):
 p=rs[pi];d=p['depth']
 if p['pid'] in MANUAL:
  sa,sb,se=MANUAL[p['pid']]
  def after(step,start):
   return next((i for i in range(start+1,len(rs)) if rs[i]['n']==step),None)
  a=after(sa,pi)
  if a is None:return None
  b=after(sb,a)
  if b is None:return None
  e=after(se,b) if se is not None else len(rs)
  if e is None or not(pi<a<b<e):return None
  return {'kind':'manual_verified','a':a,'b':b,'e':e,'merge':se is not None}
 if not binary_lexical(p['text']):return None
 scope_end=len(rs)
 for j in range(pi+1,len(rs)):
  if rs[j]['depth']<d:scope_end=j;break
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
 t=table(width,[width],'PropositionDivisionBranchProof',bidi=True)
 for r in sl:
  tr=deepcopy(r['tr']);cs=tr.findall(W+'tc')
  if len(cs)<2+parent_depth:raise ValueError('branch row shallower than parent')
  for _ in range(parent_depth):cs=tr.findall(W+'tc');tr.remove(cs[1])
  t.append(tr)
 resize_proof(t,width);return t
def branch_row(t,rs,pi,st,width):
 d=rs[pi]['depth'];grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')];maxd=len(grid)-2;content=sum(grid[1+d:])
 tr=E.Element(W+'tr');num=sub(tr,'tc');width_cell(num,grid[0]);borders(num);tiny_p(num)
 for k in range(d):tc=sub(tr,'tc');width_cell(tc,grid[1+k]);borders(tc,{'right'});tiny_p(tc)
 tc=sub(tr,'tc');width_cell(tc,content,span=maxd-d+1);borders(tc);tc.append(connector(content,True))
 half=content//2;bt=table(content,[half,content-half],'PropositionExhaustiveDivision',bidi=True);br=sub(bt,'tr')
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
def strip_existing(root):
 restored={'proposition':0,'continuation_promoted':0}
 for t in list(root.iter(W+'tbl')):
  if cap(t)!='MainFitchContinuous':continue
  grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')]
  for tr in list(t.findall(W+'tr')):
   cs=tr.findall(W+'tc')
   if not cs:continue
   div=None;proof_caption=None;kind=None
   for div_caption,branch_caption,label in (
    ('PropositionExhaustiveDivision','PropositionDivisionBranchProof','proposition'),
    ('ContinuationExhaustiveDivision','ContinuationDivisionBranchProof','continuation_promoted')):
    div=next((nt for nt in cs[-1].iter(W+'tbl') if cap(nt)==div_caption),None)
    if div is not None:
     proof_caption=branch_caption;kind=label;break
   if div is None:continue
   pd=max(0,len(cs)-2);out=[];brow=div.find(W+'tr');bcells=brow.findall(W+'tc') if brow is not None else []
   if len(bcells)!=2:raise ValueError('division must have two branches')
   for bc in bcells:
    proof=next((nt for nt in bc.iter(W+'tbl') if cap(nt)==proof_caption),None)
    if proof is None:raise ValueError('branch proof missing')
    for br in proof.findall(W+'tr'):out.append(restore_parent_rails(deepcopy(br),pd,grid))
   idx=t.index(tr);t.remove(tr)
   for off,br in enumerate(out):t.insert(idx+off,br)
   restored[kind]+=1
 return restored
def pstyle(p):
 x=p.find(W+'pPr/'+W+'pStyle')
 return x.get(W+'val','') if x is not None else ''
def proposition_number(p):
 if p.tag!=W+'p' or pstyle(p)!='Heading3':return None
 m=re.match(r'^القضية\s+([0-9٠-٩۰-۹]+)(?:\s|$)',txt(p).strip())
 if not m:return None
 n=int(m.group(1).translate(DIG))
 return n if 0<=n<=35 else None
def chapter_tables(root):
 body=root.find(W+'body');out=[];active=False;current=None;seen=set()
 for ch in list(body):
  if ch.tag==W+'p':
   label=txt(ch).strip()
   if active and pstyle(ch)=='Heading1' and label=='الباب الثاني':break
   q=proposition_number(ch)
   if q is not None:
    if q==0 and not active:active=True
    if active:
     current=q;seen.add(q)
   continue
  if active and current is not None and ch.tag==W+'tbl' and cap(ch)=='MainFitchContinuous':
   out.append((current,ch))
 if seen!=set(range(36)):
  raise ValueError(('proposition heading coverage mismatch',sorted(seen)))
 return out,sorted(seen)
def signature(root):return [(p.get(PID),txt(p)) for p in root.iter(W+'p') if p.get(PID) or txt(p)]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 with ZipFile(a.input) as z:
  root=E.fromstring(z.read('word/document.xml'))
  text_repairs=apply_text_repairs(root)
  page_guards=apply_page_guards(root)
  table_page_guards=apply_table_page_breaks(root)
  before=signature(root)
  existing_divisions=[t for t in root.iter(W+'tbl') if cap(t)=='PropositionExhaustiveDivision']
  existing_branch_proofs=[t for t in root.iter(W+'tbl') if cap(t)=='PropositionDivisionBranchProof']
  existing_connectors=[t for t in root.iter(W+'tbl') if cap(t)=='PropositionDivisionConnector']
  body=root.find(W+'body');headings=[];heading_seen=set();active=False
  for ch in list(body):
   if ch.tag!=W+'p':continue
   label=txt(ch).strip()
   if active and pstyle(ch)=='Heading1' and label=='الباب الثاني':break
   q=proposition_number(ch)
   if q is not None:
    if q==0 and not active:active=True
    if active and q not in heading_seen:
     headings.append(q)
     heading_seen.add(q)
  if existing_divisions:
   manifest_path=ROOT/'review/proposition-exhaustive-division-verification.json'
   manifest=json.loads(manifest_path.read_text(encoding='utf-8'))
   assert headings==list(range(36)),('proposition heading coverage mismatch',headings)
   assert len(existing_divisions)==manifest['formatted_count'],(len(existing_divisions),manifest['formatted_count'])
   assert len(existing_branch_proofs)==2*manifest['formatted_count'],(len(existing_branch_proofs),manifest['formatted_count'])
   merges=sum(1 for x in manifest['formatted'] if x.get('merge'))
   assert len(existing_connectors)==manifest['formatted_count']+merges,(len(existing_connectors),manifest['formatted_count'],merges)
   ids={p.get(PID) for p in root.iter(W+'p') if p.get(PID)}
   needed={x['pid'] for x in manifest['formatted']}|{x['pid'] for x in manifest['skipped']}|{x['pid'] for x in manifest.get('nested_linear',[])}
   missing=needed-ids
   if '2ADEE208' in missing:
    proof_tables,_=chapter_tables(root)
    rebound=any(unit==20 and any(x['n']==38 for x in rows(t)) for unit,t in proof_tables)
    assert rebound,('stale proposition-20 guard could not be rebound by logical identity')
    missing=missing-{'2ADEE208'}
   assert not missing,('existing division manifest pid missing',sorted(missing))
   for t in existing_divisions:
    rr=t.findall(W+'tr');assert len(rr)==1
    cc=rr[0].findall(W+'tc');assert len(cc)==2
    for cell in cc:
     proofs=[x for x in cell.iter(W+'tbl') if cap(x)=='PropositionDivisionBranchProof']
     assert len(proofs)==1
   report={k:deepcopy(v) for k,v in manifest.items() if k!='output_sha256'}
   report['input_mode']='already_divided_verified'
   report['physical_existing_divisions_verified']=len(existing_divisions)
   report['physical_existing_branch_proofs_verified']=len(existing_branch_proofs)
   report['physical_existing_connectors_verified']=len(existing_connectors)
   report['division_text_repairs']=text_repairs
   report['division_text_repair_count']=len(text_repairs)
   report['page_break_before_divisions']=page_guards
   report['table_page_break_before_divisions']=table_page_guards
   report['visible_text_and_paraids_preserved']=True
   after=signature(root)
   if before!=after:raise AssertionError('visible text or paraId order changed')
   xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
   with ZipFile(a.output,'w') as out:
    for info in z.infolist():out.writestr(copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
   with ZipFile(a.output) as zz:assert zz.testzip() is None
   report['output_sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest()
   a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
   print(json.dumps({k:v for k,v in report.items() if k not in ('formatted','skipped')},ensure_ascii=False))
   return
  restored=strip_existing(root);tables,headings=chapter_tables(root);report={'range':'proposition-0-through-35','proposition_headings':headings,'proof_tables':len(tables),'division_text_repairs':text_repairs,'division_text_repair_count':len(text_repairs),'page_break_before_divisions':page_guards,'table_page_break_before_divisions':table_page_guards,'existing_divisions_stripped':restored,'formatted':[],'skipped':[],'input_mode':'raw_rebuild'}
  for unit,t in tables:
   rs=rows(t);width=int(t.find(W+'tblPr/'+W+'tblW').get(W+'w'));cursor=0
   while True:
    rs=rows(t);found=None
    for pi in range(cursor,len(rs)):
     r=rs[pi]
     if r['n'] is None or not explicit_candidate(r):continue
     st=structure(rs,pi)
     if st is None:
      report['skipped'].append({'proposition':unit,'pid':r['pid'],'step':r['n'],'reason':'no_verified_two_branch_geometry','text':r['text']});continue
     found=(pi,st);break
    if found is None:break
    pi,st=found;r=rs[pi];special=branch_row(t,rs,pi,st,width);target=rs[st['a']]['tr'];idx=t.index(target)
    for x in rs[st['a']:st['e']]:t.remove(x['tr'])
    t.insert(idx,special)
    report['formatted'].append({'proposition':unit,'pid':r['pid'],'step':r['n'],'kind':st['kind'],'merge':st['merge'],'branch1_first':rs[st['a']]['n'],'branch2_first':rs[st['b']]['n'],'common_step':rs[st['e']]['n'] if st['e']<len(rs) else None,'text':r['text']})
    nr=rows(t);cursor=next(i for i,x in enumerate(nr) if x['tr'] is special)+1
  formatted_pids={x['pid'] for x in report['formatted']}
  nested=[]
  for nt in root.iter(W+'tbl'):
   if cap(nt)!='PropositionDivisionBranchProof':continue
   for rr in rows(nt):
    if rr['n'] is not None and rr['pid'] not in formatted_pids and explicit_candidate(rr):
     nested.append({'pid':rr['pid'],'step':rr['n'],'reason':'nested_inside_half_page_branch_kept_linear','text':rr['text']})
  report['nested_linear']=nested;report['nested_linear_count']=len(nested)
  after=signature(root)
  if before!=after:raise AssertionError('visible text or paraId order changed')
  xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  with ZipFile(a.output,'w') as out:
   for info in z.infolist():out.writestr(copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
 with ZipFile(a.output) as z:assert z.testzip() is None
 report['formatted_count']=len(report['formatted']);report['skipped_count']=len(report['skipped']);report['proposition_counts']={str(n):sum(1 for x in report['formatted'] if x.get('proposition')==n) for n in range(36)};report['visible_text_and_paraids_preserved']=True;report['output_sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest();a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:v for k,v in report.items() if k not in ('formatted','skipped')},ensure_ascii=False))
if __name__=='__main__':main()
