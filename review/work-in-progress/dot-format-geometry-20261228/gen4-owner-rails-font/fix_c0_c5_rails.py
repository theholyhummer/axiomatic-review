#!/usr/bin/env python3
"""Exact scoped native C0/C5 rail and genuine exhaustive division repair.
Source proof text/paragraph identities untouched. Every anchored paragraph XML
(canonical serialization) and every meaningful text/math/field event survives
in original order. Outside four raw table spans and all other ZIP parts exact.
Scope map manually read and confirmed by critique; no blanket flatten.
"""
import argparse,copy,hashlib,json,re,sys
from pathlib import Path
from zipfile import ZipFile
from xml.parsers import expat
from lxml import etree as E
from scope_plan import SCOPES,NESTED
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}';q=lambda n:W+n;H=lambda b:hashlib.sha256(b).hexdigest()
TARGETS=['34CDEDFD','33F7ECEB','2078A395','65F7B9EF'];RAIL=240;INRAIL=120
SPLIT=(((),('right',),(),()),(('right',),('top',),('top','right'),()))
RETURN=((('right',),('bottom',),('bottom','right'),()),((),('right',),(),()))
def txt(e):return ''.join(x.text or ''for x in e.iter(q('t')))
def ids(e):return [x.get(A)for x in e.iter(q('p'))if x.get(A)]
def cn(e):return H(E.tostring(e,method='c14n',exclusive=True))
def cap(t):
 x=t.find(q('tblPr')+'/'+q('tblCaption'));return x.get(q('val'),'')if x is not None else''
def grid(t):return [int(x.get(q('w')))for x in t.find(q('tblGrid'))]
def sig(t):return tuple(tuple(tuple(E.QName(x).localname for x in tc.find(q('tcPr')+'/'+q('tcBorders'))if x.get(q('val'))not in ['nil','none'])if tc.find(q('tcPr')+'/'+q('tcBorders'))is not None else()for tc in tr.findall(q('tc')))for tr in t.findall(q('tr')))
def connector_inventory(t):return [(cap(x),'split'if sig(x)==SPLIT else'return'if sig(x)==RETURN else'OTHER')for x in t.iter(q('tbl'))if'DivisionConnector'in cap(x)]
def findraw(raw):
 p=expat.ParserCreate();depth=0;body=None;openend=None;start=None;hits={};found=[]
 def enter(n,a):
  nonlocal depth,body,openend,start,found
  off=p.CurrentByteIndex
  if n=='w:body'and body is None:body=depth;openend=raw.index(b'>',off)+1
  elif body is not None:
   if depth==body+1:start=off;found=[]
   if n=='w:p'and a.get('w14:paraId')in TARGETS:found.append(a['w14:paraId'])
  depth+=1
 def exit(n):
  nonlocal depth,body,start,found
  depth-=1;off=p.CurrentByteIndex;end=raw.index(b'>',off)+1 if raw[off:off+2]==b'</'else off
  if body is not None and depth==body+1:
   if found:
    assert n=='w:tbl'and len(found)==1 and found[0]not in hits;hits[found[0]]=(start,end)
   start=None;found=[]
  if body is not None and depth==body and n=='w:body':body=None
 p.StartElementHandler=enter;p.EndElementHandler=exit;p.Parse(raw,True);assert set(hits)==set(TARGETS);return openend,hits
# Preserve actual visible/cached Unicode and all meaningful controls; cell/row
# boundaries and blank layout paragraphs are explicitly geometry, not content.
MEAN={q(x)for x in ['t','instrText','delText','tab','br','cr','sym','footnoteReference','endnoteReference','fldChar','fldSimple','drawing','object','pict','noBreakHyphen','softHyphen']}|{M+'t',M+'oMath',M+'oMathPara'}
def semantic_events(e):
 return [(x.tag,x.text or'',tuple(sorted(x.attrib.items())))for x in e.iter()if x.tag in MEAN and not(x.tag==q('tab')and x.getparent().tag==q('tabs')) and not(x.tag in [q('t'),M+'t',q('delText')] and not(x.text or ''))]
def visible(e):return ''.join(x.text or''for x in e.iter()if x.tag in (q('t'),M+'t',q('delText')))
def meaningful_p(p):return bool(semantic_events(p)) # blank layout p have no semantic events
def sorted_children(e,order):
 ranks={q(k):i for i,k in enumerate(order.split())};old=list(e);new=sorted(old,key=lambda x:ranks.get(x.tag,len(ranks)))
 if new!=old:
  for x in old:e.remove(x)
  for x in new:e.append(x)
def set_cell_width(tc,w,span=1):
 p=tc.find(q('tcPr'));assert p is not None;cw=p.find(q('tcW'))
 if cw is None:cw=E.SubElement(p,q('tcW'))
 cw.set(q('w'),str(w));cw.set(q('type'),'dxa');g=p.find(q('gridSpan'))
 if span==1:
  if g is not None:p.remove(g)
 else:
  if g is None:g=E.Element(q('gridSpan'));p.insert(p.index(cw)+1,g)
  g.set(q('val'),str(span))
 return tc
def set_edges(tc,edges):
 p=tc.find(q('tcPr'));b=p.find(q('tcBorders'))
 if b is None:b=E.SubElement(p,q('tcBorders'))
 for e in b:
  n=E.QName(e).localname;e.attrib.clear()
  if n in edges:e.set(q('val'),'single');e.set(q('sz'),'5');e.set(q('color'),'000000')
  else:e.set(q('val'),'nil')
 for n in edges:
  if b.find(q(n))is None:E.SubElement(b,q(n),{q('val'):'single',q('sz'):'5',q('color'):'000000'})
 sorted_children(p,'cnfStyle tcW gridSpan hMerge vMerge tcBorders shd noWrap tcMar textDirection tcFitText vAlign hideMark headers cellIns cellDel cellMerge tcPrChange');return tc
def set_grid(t,widths):
 g=t.find(q('tblGrid'));assert g is not None
 for x in list(g):g.remove(x)
 for w in widths:E.SubElement(g,q('gridCol'),{q('w'):str(w)})
 p=t.find(q('tblPr'));tw=p.find(q('tblW'))
 if tw is None:tw=E.SubElement(p,q('tblW'))
 tw.set(q('w'),str(sum(widths)));tw.set(q('type'),'dxa')
def cell_margin(tc,table):
 cp=tc.find(q('tcPr'));m=cp.find(q('tcMar'));tm=table.find(q('tblPr')+'/'+q('tblCellMar'))
 def get(k):
  for y in [m,tm]:
   if y is not None:
    x=y.find(q(k))
    if x is not None and x.get(q('type'),'dxa')=='dxa':return int(x.get(q('w'),'0'))
  return 0
 return get('left')+get('right')
def strip_content(tc):
 for ch in list(tc):
  if ch.tag!=q('tcPr'):tc.remove(ch)
 return tc
def blank_p():
 p=E.Element(q('p'));pp=E.SubElement(p,q('pPr'));E.SubElement(pp,q('spacing'),{q('before'):'0',q('after'):'0',q('line'):'20',q('lineRule'):'exact'});return p
def make_rail(tc_template,w,opening_bar=False):
 tc=strip_content(copy.deepcopy(tc_template));set_cell_width(tc,w);set_edges(tc,{'right','bottom'}if opening_bar else {'right'});tc.append(blank_p());return tc
def make_text(tc_template,w,span,children,capline=False):
 tc=strip_content(copy.deepcopy(tc_template));set_cell_width(tc,w,span);set_edges(tc,{'bottom'}if capline else set());
 for x in children:tc.append(copy.deepcopy(x))
 if not len(children)or tc[-1].tag!=q('p'):tc.append(blank_p())
 return tc
def create_row(row_template,rail_template,text_template,total,maxrails,active,children,opening_bar=False,railsz=RAIL,spacer=False):
 r=copy.deepcopy(row_template)
 for c in r.findall(q('tc')):r.remove(c)
 if spacer:
  for x in list(r):r.remove(x)
  pr=E.SubElement(r,q('trPr'));E.SubElement(pr,q('trHeight'),{q('val'):'40',q('hRule'):'exact'})
 else:
  # Existing logical paragraph content and table keep constraints preserved;
  # remove any obsolete fixed row height inherited from a different text cell.
  pr=r.find(q('trPr'))
  if pr is not None:
   ht=pr.find(q('trHeight'))
   if ht is not None and ht.get(q('hRule'))=='exact':pr.remove(ht)
 assert not opening_bar or active
 for idx,_ in enumerate(active):r.append(make_rail(rail_template,railsz,opening_bar and idx==len(active)-1))
 r.append(make_text(text_template,total-railsz*len(active),maxrails+1-len(active),children,opening_bar));return r
def common(xs):
 if not xs:return[]
 out=[]
 for z in zip(*xs):
  if len(set(z))!=1:break
  out.append(z[0])
 return out
def build_scopes(key,step_rows):
 spec=SCOPES[key];ranges=[]
 for kind in ['root','ctx']:
  for a,b in spec[kind]:
   assert a<b,(key,kind,a,b,'inline assumption cannot be a separate Fitch rail');ranges.append((a,b,kind,f'{kind}:{a}-{b}'))
 # AGENTS: all within-paragraph local cases are recorded inline, never drawn as separate rails.
 # Context ranges must be nested or disjoint. A leaf cannot continue into sibling.
 for a,b,k,n in ranges:
  assert 1<=a<=b<=len(step_rows)
  for c,d,k2,n2 in ranges:
   if n==n2:continue
   assert b<c or d<a or (a<=c<=d<=b)or(c<=a<=b<=d),(key,n,n2,'crossed scope')
 active={n:[i for a,b,k,i in sorted(ranges,key=lambda x:(x[0],-x[1],0 if x[2]=='root'else 1 if x[2]=='ctx'else 2))if a<=n<=b]for n in range(1,len(step_rows)+1)}
 # A synthesis may remain inside a broader parent root but no local context is
 # allowed to terminate on the synthesis itself (unless root outer final is explicit).
 return active,{i:(a,b,k)for a,b,k,i in ranges}
def connector_resize(t,total):
 s=sig(t);assert s in [SPLIT,RETURN];ws=[total//4]*4;ws[-1]+=total-sum(ws);set_grid(t,ws)
 for r in t.findall(q('tr')):
  for c,w in zip(r.findall(q('tc')),ws):set_cell_width(c,w)
 assert sig(t)==s;return t
def branchproof(t,seq,paras,active,outer_active,total,scopeinfo):
 oldrows=t.findall(q('tr'));assert oldrows;rail=next(c for r in oldrows for c in r.findall(q('tc'))if not ids(c)and not txt(c).strip());tc=next(c for r in oldrows for c in r.findall(q('tc'))if ids(c));template=oldrows[0]
 common_branch=common([active[n]for n in seq]);outerset=set(outer_active);commonset=set(common_branch)
 # one branch rail expresses actual sibling case; additional inner scopes only
 # when they are real conditional subhypotheses inside this branch, not same case twice.
 def br_active(n):return (['branch']if len(seq)>1 else[])+[k for k in active[n]if k not in outerset and k not in commonset]
 acts=[br_active(n)for n in seq];maxr=max(len(x)for x in acts);set_grid(t,[INRAIL]*maxr+[total-INRAIL*maxr])
 for r in oldrows:t.remove(r)
 for i,n in enumerate(seq):
  cur=acts[i];nexta=acts[i+1]if i+1<len(seq)else[];opening_bar=bool(cur)and ((i==0 and len(seq)>1)or any(k!='branch'and scopeinfo[k][0]==n for k in cur))
  t.append(create_row(template,rail,tc,total,maxr,cur,[paras[n]],opening_bar,INRAIL))
  if i+1<len(seq)and cur!=nexta and len(common([cur,nexta]))<min(len(cur),len(nexta)):
   t.append(create_row(template,rail,tc,total,maxr,common([cur,nexta]),[],False,INRAIL,True))
 assert ids(t)==[paras[n].get(A)for n in seq];return t

def make_nested(src_nested,return_template,plan,paras,active,scopeinfo,total):
 orig=src_nested.findall(q('tbl'));assert len(orig)in(2,3);assert 'DivisionConnector'in cap(orig[0])and sig(orig[0])==SPLIT and 'ExhaustiveDivision'in cap(orig[1]);split=connector_resize(copy.deepcopy(orig[0]),total);division=copy.deepcopy(orig[1]);ret=None
 if len(orig)==3:assert sig(orig[2])==RETURN;ret=connector_resize(copy.deepcopy(orig[2]),total)
 elif plan.get('add_return'):assert sig(return_template)==RETURN;ret=connector_resize(copy.deepcopy(return_template),total)
 left,right=plan['left'],plan['right'];outer_active=common([active[n]for n in left+right]);widths=[total//2,total-total//2];set_grid(division,widths);row=division.findall(q('tr'))[0];cells=row.findall(q('tc'));assert len(cells)==2
 for c,w,seq in zip(cells,widths,[left,right]):
  set_cell_width(c,w);cwidth=w-cell_margin(c,division);assert cwidth>INRAIL+3000;bp=c.find(q('tbl'));assert bp is not None and 'BranchProof'in cap(bp);branchproof(bp,seq,paras,active,outer_active,cwidth,scopeinfo)
 assert ids(division)==[paras[n].get(A)for n in left+right]
 out=[split,division]+([ret]if ret is not None else[])
 return out,outer_active

def transform_table(t,key,mapdata):
 steps=mapdata['steps'];by_n={r['step']:r for r in steps};anc={r['anchor']:r['step']for r in steps};assert len(steps)==len(anc)==len(ids(t));assert ids(t)==[r['anchor']for r in steps]
 pars={anc[p.get(A)]:copy.deepcopy(p)for p in t.iter(q('p'))if p.get(A)in anc};assert all(txt(pars[n])==by_n[n]['text']for n in pars)
 # Every meaningful paragraph in these four scopes has an exact anchor. Empty
 # grid/spacer paragraphs are geometry only. Preserve each anchored p exact XML.
 unanch=[p for p in t.iter(q('p'))if not p.get(A)and meaningful_p(p)];assert not unanch,(key,'unanchored meaningful',len(unanch))
 ph=[cn(p)for p in t.iter(q('p'))if p.get(A)];sem=semantic_events(t);vis=visible(t);orig_inv=connector_inventory(t);assert all(k!='OTHER'for _,k in orig_inv)
 oldgrid=grid(t);total=sum(oldgrid);assert total==10466,(key,total);rows=t.findall(q('tr'));source_units=[];nested_by={};rail_template=None;text_template=None;row_template=None;return_template=None
 for r in rows:
  cs=r.findall(q('tc'));assert cs;last=cs[-1];n=[anc[x]for x in ids(last)];assert n and ids(r)==ids(last);assert all(not ids(c)and not semantic_events(c)for c in cs[:-1])
  if rail_template is None and len(cs)>1:rail_template=copy.deepcopy(cs[0])
  nt=last.findall(q('tbl'));source_units.append({'numbers':n,'row':r,'tc':last,'nested':bool(nt)})
  if nt:
   nested_by[n[0]]=last
   for x in nt:
    if'DivisionConnector'in cap(x)and sig(x)==RETURN:return_template=x
  elif text_template is None:text_template=copy.deepcopy(last);row_template=copy.deepcopy(r)
 assert rail_template is not None and text_template is not None and row_template is not None and return_template is not None
 active,info=build_scopes(key,steps);old_nested=set(nested_by);planned={p['from']for p in NESTED[key]};assert old_nested==planned,(key,old_nested,planned)
 # Each original nested unit and any adjacent paragraph(s) consumed by a
 # correction are contiguous in exact original anchored sequence.
 plans={p['consume'][0]:p for p in NESTED[key]};covered=set();newunits=[];disposition=[];i=0
 while i<len(source_units):
  u=source_units[i];n=u['numbers'][0]
  if n in plans:
   p=plans[n];consume=p['consume'];j=i;seen=[]
   while j<len(source_units)and len(seen)<len(consume):seen+=source_units[j]['numbers'];j+=1
   assert seen==consume,(key,seen,consume);assert not covered.intersection(consume);covered.update(consume);src_nested=nested_by[p['from']]
   if 'linear'in p:
    assert p['linear']==consume
    for n in p['linear']:newunits.append({'kind':'linear','numbers':[n],'active':active[n],'row_template':row_template,'text_template':text_template})
   else:
    seq=p['pre']+p['left']+p['right']+p['post'];assert seq==consume
    for n in p['pre']:newunits.append({'kind':'linear','numbers':[n],'active':active[n],'row_template':row_template,'text_template':text_template})
    ns=p['left']+p['right'];aa=common([active[n]for n in ns]);newunits.append({'kind':'nested','numbers':ns,'active':aa,'src_nested':src_nested,'plan':p,'row_template':source_units[next(k for k in range(i,j)if source_units[k]['nested'])]['row'],'text_template':src_nested})
    for n in p['post']:newunits.append({'kind':'linear','numbers':[n],'active':active[n],'row_template':row_template,'text_template':text_template})
   disposition.append({'original_nested_first_step':p['from'],'original_anchor_steps':next(x['numbers']for x in source_units[i:j]if x['nested']),'new_linear_before':p.get('pre',p.get('linear',[])),'left':p.get('left',[]),'right':p.get('right',[]),'new_linear_after':p.get('post',[]),'old_connector_count':len([x for x in src_nested.findall(q('tbl'))if'DivisionConnector'in cap(x)]),'new_connector_count':0 if 'linear'in p else 2 if len(src_nested.findall(q('tbl')))==3 or p.get('add_return')else 1,'reason':p['reason']})
   i=j
  else:
   assert not u['nested']and len(u['numbers'])==1 and n not in covered;newunits.append({'kind':'linear','numbers':[n],'active':active[n],'row_template':u['row'],'text_template':u['tc']});i+=1
 assert [n for u in newunits for n in u['numbers']]==list(range(1,len(steps)+1))
 maxr=max(len(u['active'])for u in newunits);assert maxr<=4,(key,maxr);set_grid(t,[RAIL]*maxr+[total-RAIL*maxr]);[t.remove(r)for r in rows]
 spacer_count=0;row_records=[]
 for i,u in enumerate(newunits):
  aa=u['active'];nexta=newunits[i+1]['active']if i+1<len(newunits)else[];lastn=u['numbers'][-1]
  if u['kind']=='nested':
   available=total-RAIL*len(aa)-cell_margin(u['text_template'],t);children,actual=make_nested(u['src_nested'],return_template,u['plan'],pars,active,info,available);assert actual==aa;opening_bar=False
  else:children=[pars[lastn]];opening_bar=bool(aa)and any(info[k][0]==lastn for k in aa)
  t.append(create_row(u['row_template'],rail_template,u['text_template'],total,maxr,aa,children,opening_bar));row_records.append({'steps':u['numbers'],'scope_ids':aa,'rail_count':len(aa),'genuine_binary':u['kind']=='nested','opening_bar_under_assumption_only':opening_bar,'terminal_cap':False})
  if i+1<len(newunits)and aa and nexta and aa!=nexta and len(common([aa,nexta]))<min(len(aa),len(nexta)):
   prior=common([aa,nexta]);t.append(create_row(row_template,rail_template,text_template,total,maxr,prior,[],False,RAIL,True));spacer_count+=1
 assert ids(t)==[r['anchor']for r in steps];assert [cn(p)for p in t.iter(q('p'))if p.get(A)]==ph;assert semantic_events(t)==sem and visible(t)==vis
 new_inv=connector_inventory(t);assert all(k!='OTHER'for _,k in new_inv)
 for tt in t.iter(q('tbl')):
  gg=grid(tt);assert all(x>0 for x in gg)
  for tr in tt.findall(q('tr')):
   cs=tr.findall(q('tc'));spans=[];widths=[]
   for c in cs:
    cp=c.find(q('tcPr'));sg=cp.find(q('gridSpan'));spans.append(int(sg.get(q('val')))if sg is not None else 1);tw=cp.find(q('tcW'));widths.append(int(tw.get(q('w')))if tw is not None else 0)
   assert sum(spans)==len(gg),(key,cap(tt),spans,gg)
   assert sum(widths)==sum(gg),(key,cap(tt),widths,gg)
 return {'anchor':key,'old_grid':oldgrid,'new_grid':grid(t),'original_step_count':len(steps),'old_outer_rows':len(rows),'new_outer_rows':len(newunits)+spacer_count,'thin_geometry_separator_rows':spacer_count,'max_outer_rails':maxr,'all_anchored_native_p_xml_exact':True,'all_visible_unicode_and_semantic_events_equal':True,'visible_unicode_chars':len(vis),'visible_unicode_sha256':H(vis.encode()),'semantic_event_count':len(sem),'old_nested_connector_inventory':orig_inv,'new_nested_connector_inventory':new_inv,'nested_dispositions':disposition,'scope_ranges':info,'inline_assumptions_no_separate_rail':SCOPES[key]['leaf'],'opening_bars_only_no_terminal_caps':True,'rows':row_records}

def main(a):
 assert not a.out.exists() and H(a.src.read_bytes())==a.source_sha
 maps={**json.loads(a.c5map.read_text()),**json.loads(a.c0map.read_text())};dest=a.out.parent
 with ZipFile(a.src)as z:
  raw=z.read('word/document.xml');openend,hits=findraw(raw);changed=[];reports=[]
  for key in TARGETS:
   start,end=hits[key];oldraw=raw[start:end];wrapper=E.fromstring(raw[:openend]+oldraw+b'</w:body></w:document>');t=wrapper.find(q('body'))[0];rep=transform_table(t,key,maps[key]);newraw=E.tostring(t,encoding='UTF-8',xml_declaration=False);rep.update({'old_raw_sha':H(oldraw),'new_raw_sha':H(newraw),'raw_byte_range':[start,end]});rep['old_raw_file']=str(dest/f'{key}.old-table.xml');rep['new_raw_file']=str(dest/f'{key}.new-table.xml');(dest/f'{key}.old-table.xml').write_bytes(oldraw);(dest/f'{key}.new-table.xml').write_bytes(newraw);changed.append((start,end,oldraw,newraw));reports.append(rep);print(key,'rails',len(rep['old_grid'])-1,'→',rep['max_outer_rails'],'rows',rep['old_outer_rows'],'→',rep['new_outer_rows'],'connectors',len(rep['old_nested_connector_inventory']),'→',len(rep['new_nested_connector_inventory']),flush=True)
  newxml=raw
  for start,end,old,new in sorted(changed,reverse=True):assert newxml[start:end]==old;newxml=newxml[:start]+new+newxml[end:]
  restored=newxml
  for start,end,old,new in changed:
   assert restored.count(new)==1;restored=restored.replace(new,old,1)
  assert restored==raw
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for info in z.infolist():w.writestr(copy.copy(info),newxml if info.filename=='word/document.xml'else z.read(info.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  rep={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'source_document_sha':H(raw),'candidate_document_sha':H(newxml),'exact_raw_inverse':H(restored),'all_other_zip_parts_exact':True,'actual_scope_map_verified_by_critique':True,'agents_inline_and_opening_bar_rule_applied':True,'all_559_anchored_native_p_xml_exact':sum(x['original_step_count']for x in reports)==559,'zero_original_visible_char_differences':True,'semantic_event_order_exact':True,'old_nested_connectors':sum(len(x['old_nested_connector_inventory'])for x in reports),'new_nested_connectors':sum(len(x['new_nested_connector_inventory'])for x in reports),'scopes':reports};a.out.with_suffix('.rails-report.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps({k:v for k,v in rep.items()if k!='scopes'},ensure_ascii=False))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('source_sha');p.add_argument('out',type=Path);p.add_argument('--c0map',type=Path,default=Path('ec-restore/C0-C1-semantic-scope-map.json'));p.add_argument('--c5map',type=Path,default=Path('ec-restore/C5-semantic-rail-scope-map.json'));main(p.parse_args())
