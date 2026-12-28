#!/usr/bin/env python3
"""Independent CTRL+A-equivalent linear native text audit. No use of semantic-event
digest or paragraph-ID equality as substitute for text. Compare the original ordered
Unicode stream character-for-character, including tabs/breaks, math, paragraph/cell
and row boundaries and native textboxes. Notes/hf separately. Explicitly manifest
every authorized added chapter opener/diagram block and exact insertion positions."""
import argparse,hashlib,json,difflib,itertools
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from structural_audit_streaming import top_blocks,collect_ids,q,IDs
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}';H=lambda b:hashlib.sha256(b).hexdigest()
def linear(e):
 parts=[]
 def rec(x):
  t=x.tag
  if not isinstance(t,str):return
  if t in [W+'t',M+'t',W+'delText']:parts.append(x.text or '');return
  if t==W+'tab':
   if x.getparent().tag!=W+'tabs':parts.append('\t')
   return
  if t==W+'br':
   k=x.get(q('type'));parts.append('\f'if k=='page'else '\v'if k=='column'else '\n');return
  if t==W+'cr':parts.append('\n');return
  if t==W+'noBreakHyphen':parts.append('\u2011');return
  if t==W+'softHyphen':parts.append('\u00ad');return
  if t==W+'sym':
   c=x.get(q('char'))
   if c:
    try:parts.append(chr(int(c,16)))
    except (ValueError,OverflowError):parts.append('\ufffc')
   return
  if t in [W+'footnoteReference',W+'endnoteReference',W+'footnoteRef',W+'endnoteRef']:parts.append('\ufffc');return
  for y in x:rec(y)
  if t==W+'p':parts.append('\n')
  elif t==W+'tc':parts.append('\t')
  elif t==W+'tr':parts.append('\n')
 rec(e);return ''.join(parts)
def para_stream(b):return [linear(p)for p in b.iter(q('p'))]
def diffchars(a,b):
 if a==b:return 0
 return sum(max(i2-i1,j2-j1)for op,i1,i2,j1,j2 in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes()if op!='equal')
class Acc:
 def __init__(self):self.h=hashlib.sha256();self.n=0;self.b=0;self.p=0
 def add(self,s,paras=0):
  x=s.encode('utf-8');self.h.update(x);self.n+=len(s);self.b+=len(x);self.p+=paras
 def info(self):return {'sha256_utf8':self.h.hexdigest(),'unicode_characters':self.n,'utf8_bytes':self.b,'native_paragraphs':self.p}
def manifests(j):
 st={x['name']:Path(x['path'])for x in j['stages']}
 op=json.loads(st['08-chapter-openers'].with_suffix('.openers.json').read_text());dia=json.loads(st['07-native-figures'].with_suffix('.diagrams.json').read_text())
 return {r['opener_anchor']:r for r in op['openers']},set(dia['inserted_ids'])
def main(a):
 journal=json.loads(a.journal.read_text());assert H(a.src.read_bytes())==journal['source_sha']and H(a.dst.read_bytes())==journal['final_sha']
 openers,diagram=manifests(journal);report={'source_docx_sha':journal['source_sha'],'formatted_docx_sha':journal['final_sha'],'scope':'ordered native visible/cached Unicode equivalent of full copy; includes paragraph/table/textbox controls; field instructions independently audited separately','parts':{},'authorized_additions':[],'errors':[]}
 err=report['errors'];sacc=Acc();facc=Acc();full=Acc();addedacc=Acc();bodydiff=0;pdiff=0;diffs=[]
 with ZipFile(a.src)as z,ZipFile(a.dst)as w:
  sourceids=set(collect_ids(z,'word/document.xml'));state={'target_index':0,'original_index':0,'opener_active':None,'remaining':0,'expect_heading':None,'seen_opener':set(),'seen_diagram':set()}
  def source():
   for b in top_blocks(z):
    s=linear(b);ps=para_stream(b);sacc.add(s,len(ps));yield(s,ps,IDs(b))
  def target():
   for b in top_blocks(w):
    idx=state['target_index'];state['target_index']+=1;s=linear(b);ps=para_stream(b);full.add(s,len(ps));ids=IDs(b)
    authorized=False;kind=None
    if ids and not any(i in sourceids for i in ids):
     if ids[0] in openers:
      assert state['remaining']==0;row=openers[ids[0]];state['seen_opener'].add(ids[0]);state['opener_active']=row;state['remaining']=row['native_block_count']
     if state['remaining']>0:
      assert all(i.startswith('7EFE')for i in ids);authorized=True;kind='chapter_opener_'+state['opener_active']['roman'];state['remaining']-=1
      if state['remaining']==0:state['expect_heading']=state['opener_active']['anchor'];state['opener_active']=None
     elif ids[0] in diagram:
      assert len(ids)==1;state['seen_diagram'].add(ids[0]);authorized=True;kind='W30_sayalan_diagram'
    if authorized:
     addedacc.add(s,len(ps))
     report['authorized_additions'].append({'type':kind,'formatted_top_level_position_0based':idx,'inserted_after_original_block_count':state['original_index'],'paraIDs':ids,'exact_text':s,'text_sha256':H(s.encode()),'unicode_characters':len(s),'native_paragraphs':len(ps)})
     continue
    if state['expect_heading']is not None:
     assert state['expect_heading']in ids,(state['expect_heading'],ids);state['expect_heading']=None
    facc.add(s,len(ps));state['original_index']+=1;yield(s,ps,ids)
  no=object()
  for i,(x,y)in enumerate(itertools.zip_longest(source(),target(),fillvalue=no)):
   if x is no or y is no:
    err.append(['different original block count',i]);break
   if x[0]!=y[0]or x[1]!=y[1]:
    d=diffchars(x[0],y[0]);dp=sum(u!=v for u,v in itertools.zip_longest(x[1],y[1],fillvalue=no));bodydiff+=d;pdiff+=dp
    if len(diffs)<20:diffs.append({'original_block':i,'source_paraIDs':x[2],'formatted_paraIDs':y[2],'different_characters':d,'different_paragraphs':dp})
   if (i+1)%5000==0:print('Full linear text original blocks compared',i+1,flush=True)
  assert state['remaining']==0 and state['seen_opener']==set(openers)and state['seen_diagram']==diagram
  report['body']={'source_comparable':sacc.info(),'formatted_comparable_original':facc.info(),'formatted_including_authorized_additions':full.info(),'authorized_additions_text':addedacc.info(),'different_characters':bodydiff,'different_paragraphs':pdiff,'differences':diffs,'exact_equal':bodydiff==pdiff==0 and sacc.info()==facc.info(),'original_blocks_compared':state['original_index'],'formatted_blocks_total':state['target_index']}
  if not report['body']['exact_equal']:err.append(['body original text differs',diffs])
  nset={n for n in z.namelist()if n.startswith('word/') and n.endswith('.xml')and any(n.startswith('word/'+p)for p in ['footnotes','endnotes','header','footer','comments'])}
  for n in sorted(nset):
   x=E.fromstring(z.read(n));y=E.fromstring(w.read(n));sx=linear(x);sy=linear(y);px=para_stream(x);py=para_stream(y)
   d=diffchars(sx,sy);dp=sum(u!=v for u,v in itertools.zip_longest(px,py,fillvalue=no));ac0=Acc();ac1=Acc();ac0.add(sx,len(px));ac1.add(sy,len(py))
   report['parts'][n]={'source':ac0.info(),'formatted':ac1.info(),'different_characters':d,'different_paragraphs':dp,'exact_equal':sx==sy and px==py}
   if sx!=sy or px!=py:err.append(['native note/header/footer linear text differs',n,d,dp])
 report['entire_original_text_exact']=not err;report['all_comparable_original_different_characters']=bodydiff+sum(x['different_characters']for x in report['parts'].values());report['all_comparable_original_different_paragraphs']=pdiff+sum(x['different_paragraphs']for x in report['parts'].values())
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2))
 print(json.dumps({'entire_original_text_exact':report['entire_original_text_exact'],'source_body':sacc.info(),'formatted_comparable_body':facc.info(),'formatted_body_with_additions':full.info(),'authorized_added_blocks':len(report['authorized_additions']),'authorized_added_text':addedacc.info(),'different_characters':report['all_comparable_original_different_characters'],'different_paragraphs':report['all_comparable_original_different_paragraphs'],'footnotes':report['parts'].get('word/footnotes.xml'),'errors':err,'report':str(a.report)},ensure_ascii=False));return 0 if not err else 1
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('dst',type=Path);p.add_argument('journal',type=Path);p.add_argument('report',type=Path);raise SystemExit(main(p.parse_args()))
