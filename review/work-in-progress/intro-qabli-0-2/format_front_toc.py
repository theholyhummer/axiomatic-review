#!/usr/bin/env python3
"""Rewrite only the *front* native TC/PAGEREF TOC, its marks and TOC1/2 styles.
Input is untouched; no office resave, no fabricated page cache. Optional
JSON page cache from an actual independent full-document layout engine.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import deepcopy,copy
from collections import Counter
from lxml import etree as E
import sys,json,re,hashlib
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DOC='word/document.xml';STY='word/styles.xml';SET='word/settings.xml'
XMLSPACE='{http://www.w3.org/XML/1998/namespace}space'
CODE=r' TOC \f F \h \z '
root_rows=[
 ('700C6002','FrontIndexTerms','68CE48BF','توضيح المصطلحات والرموز الأساسية'),
 ('700C6003','FrontIndexIntroduction','5502E895','المقدمة'),
 ('700C6004','FrontIndexChapter0','40BC3025','الباب صفر: القبليات (سابق على الكتاب)'),
 ('700C6005','FrontIndexChapter1','2533AD67','الباب الأول: الأسس والمبادئ'),
 ('700C6006','FrontIndexChapter2','2DF4A8D8','الباب الثاني: المبرهنات'),
 ('700C6007','FrontIndexChapter25','421FE9E6',None),
 ('700C6008','FrontIndexAppendix','3E56F3E9','الملحق الجدلي: الإلزامات ومباحث النبوة'),
 ('700C6009','FrontIndexChapter2Continuation','6C2E0240','تكملة الباب الثاني: الوصول من ٢١ إلى ٤٦'),
 ('700C600A','FrontIndexChapter3','7E455330','الباب الرابع: الأخلاق'),
 ('700C600B','FrontIndexDetailed',None,'الفهرس التفصيلي')]
children={
 'FrontIndexChapter0':['6C0E0200','6C0E0220','6C0E0240'],
 'FrontIndexChapter1':['6C1E0200','6C1E0220','6C1E0240','6C1E0260','6C1E0280'],
 'FrontIndexChapter2':['6C2E0200','6C2E0220'],
 'FrontIndexChapter2Continuation':['6C2E0240','6C2E0260','6C2E0280'],
 'FrontIndexChapter3':['2818E439','4B82F731','40088BA9']}
def xml(node):return E.tostring(node,encoding='UTF-8',with_tail=False)
def sha(data):return hashlib.sha256(data).hexdigest()
def alltext(node):return ''.join(t.text or '' for t in node.iter(W+'t'))
def add(parent,tag,attrs={}):return E.SubElement(parent,W+tag,{W+k:str(v) for k,v in attrs.items()})
def xmlout(root):return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
def write_rPr(parent,size,bold,rtl):
 rp=add(parent,'rPr');add(rp,'rFonts',{x:'Lotus Light' for x in ('ascii','hAnsi','cs','eastAsia')})
 add(rp,'b',{'val':int(bold)});add(rp,'bCs',{'val':int(bold)});add(rp,'color',{'val':'000000'})
 add(rp,'sz',{'val':size});add(rp,'szCs',{'val':size});add(rp,'rtl',{'val':int(rtl)});add(rp,'lang',{'val':'ar-SA','bidi':'ar-SA'})
def run(parent,text,size=28,bold=True,rtl=True):
 r=add(parent,'r');write_rPr(r,size,bold,rtl);t=add(r,'t');t.set(XMLSPACE,'preserve');t.text=text;return r
def fld(parent,kind,dirty=False,hidden=False):
 r=add(parent,'r')
 if hidden:add(add(r,'rPr'),'vanish')
 fc=add(r,'fldChar',{'fldCharType':kind})
 if dirty:fc.set(W+'dirty','true')
 return r
def instruction(parent,text,hidden=False):
 r=add(parent,'r')
 if hidden:add(add(r,'rPr'),'vanish')
 t=add(r,'instrText');t.set(XMLSPACE,'preserve');t.text=text;return r
def tab_run(parent):
 r=add(parent,'r');add(r,'tab')
def ppr_geometry(pp,level,tabstop):
 for c in list(pp):
  if c.tag in [W+k for k in ('keepLines','keepNext','tabs','bidi','snapToGrid','spacing','ind','jc')]:pp.remove(c)
 # standard Word order under pPr: style, keepNext/keepLines, tabs, bidi, snapToGrid, spacing, ind, jc
 pos=1 if len(pp) and pp[0].tag==W+'pStyle' else 0
 items=[]
 def node(tag,attrs={}):return E.Element(W+tag,{W+k:str(v) for k,v in attrs.items()})
 items.append(node('keepLines'))
 # keep main chapter line with first child if any can fit normally; only row keepLines, not all main together
 tabs=node('tabs');add(tabs,'tab',{'val':'left','leader':'dot','pos':tabstop});items.append(tabs)
 items += [node('bidi',{'val':'1'}),node('snapToGrid',{'val':'0'}),
           node('spacing',{'before':45 if level==1 else 0,'after':30 if level==1 else 15,'line':240 if level==1 else 225,'lineRule':'auto'}),
           node('ind',{'left':0 if level==1 else 500,'right':'0','start':0 if level==1 else 500,'end':'0','firstLine':'0'}),
           node('jc',{'val':'right'})]
 for j,el in enumerate(items):pp.insert(pos+j,el)
def row(pid,bookmark,label,page,level,tabstop,first,last):
 p=E.Element(W+'p',{W14+'paraId':pid,W14+'textId':'77777777'})
 pp=add(p,'pPr');add(pp,'pStyle',{'val':'TOC'+str(level)});ppr_geometry(pp,level,tabstop)
 if first:fld(p,'begin',dirty=True);instruction(p,CODE);fld(p,'separate')
 link=add(p,'hyperlink',{'anchor':bookmark,'history':'1'});run(link,label,size=26 if level==1 else 24,bold=level==1,rtl=True)
 tab_run(p)
 fld(p,'begin',dirty=True);instruction(p,' PAGEREF '+bookmark+r' \h ');fld(p,'separate');run(p,page,size=24,bold=level==1,rtl=False);fld(p,'end')
 if last:fld(p,'end')
 return p
def mark(p,bid,name):
 bs=E.Element(W+'bookmarkStart',{W+'id':bid,W+'name':name})
 be=E.Element(W+'bookmarkEnd',{W+'id':bid})
 p.insert(1 if len(p) and p[0].tag==W+'pPr' else 0,bs);p.append(be)
 return bs,be
def front_instr(p):
 return [x for x in p.iter(W+'instrText') if re.match(r'^\s*TC\s+"',x.text or '') and r'\f F' in (x.text or '')]
def remove_tc(p,inst):
 # only accept a plain 3-run field for precise narrow deletion.
 runnode=inst.getparent();i=p.index(runnode)
 assert i>0 and i+1<len(p)
 prev,nxt=p[i-1],p[i+1]
 assert prev.find(W+'fldChar') is not None and prev.find(W+'fldChar').get(W+'fldCharType')=='begin'
 assert nxt.find(W+'fldChar') is not None and nxt.find(W+'fldChar').get(W+'fldCharType')=='end'
 assert not list(prev.iter(W+'t')) and not list(runnode.iter(W+'t')) and not list(nxt.iter(W+'t'))
 for c in [prev,runnode,nxt]:p.remove(c)
def remove_bookmark(p,bs):
 bid=bs.get(W+'id');matches=[x for x in p.findall(W+'bookmarkEnd') if x.get(W+'id')==bid];assert len(matches)==1
 p.remove(bs);p.remove(matches[0])
def append_tc(p,label,level):
 fld(p,'begin',hidden=True);instruction(p,' TC "'+label+r'" \f F \l '+str(level)+' ',hidden=True);fld(p,'end',hidden=True)
def existing_page(p):
 texts=list(p.iter(W+'t'));return texts[-1].text or '—' if texts else '—'
def main(src,dst,report,cache=None):
 src,dst,report=map(Path,(src,dst,report));assert src.resolve()!=dst.resolve()
 actual_cache=json.loads(Path(cache).read_text()) if cache else None
 if actual_cache:
  assert actual_cache.get('engine') and actual_cache.get('source_sha256')==sha(src.read_bytes()),'cache must originate on exact pagination candidate; source_sha256 required'
  actual_cache=actual_cache['pages']
 with ZipFile(src) as zin:
  old=E.fromstring(zin.read(DOC));r=E.fromstring(zin.read(DOC));body=r.find(W+'body')
  by={p.get(W14+'paraId'):p for p in r.iter(W+'p') if p.get(W14+'paraId')}
  title=by['700C6001'];carrier=by['700C600C'];start=body.index(title);stop=body.index(carrier)
  assert start<stop and all(x.tag==W+'p' for x in list(body)[start:stop+1])
  # Exact designated initial TOC rows, no unrelated children.
  existing=list(body)[start+1:stop]
  assert all(re.match(r'700C60[0-9A-F]{2}',p.get(W14+'paraId','')) or p.get(W14+'paraId','').startswith('77E7A0') for p in existing)
  # preserve root identifiers and already rendered cached page labels
  old_by_bookmark={}
  for p in existing:
   link=p.find(W+'hyperlink')
   if link is not None:old_by_bookmark[link.get(W+'anchor')]=p
  assert all(k in old_by_bookmark for _,k,_,_ in root_rows)
  # exact detailed content control and title: all row XML remains intact.
  detailed=[p for p in r.iter(W+'p') if alltext(p).strip()=='الفهرس التفصيلي' and p.getparent().tag==W+'sdtContent']
  assert len(detailed)==1
  details=detailed[0];detailed_rows=[xml(x) for x in list(details.getparent())[1:]]
  assert len([x for x in details.getparent().iter(W+'instrText') if 'PAGEREF DToc' in (x.text or '')])>=206
  old_outside=[(p.get(W14+'paraId'),alltext(p)) for p in old.iter(W+'p') if not (p.get(W14+'paraId') or '').startswith(('700C60','77E7A0'))]
  # Ensure total document width and no title row content changes elsewhere.
  sect=carrier.find(W+'pPr/'+W+'sectPr');assert sect is not None
  width=int(sect.find(W+'pgSz').get(W+'w'))-sum(int(sect.find(W+'pgMar').get(W+k)) for k in ('left','right'))
  tabstop=width-760
  # Build exact intended row hierarchy in physical book order.
  entries=[];used_ids={p.get(W14+'paraId') for p in r.iter(W+'p') if p.get(W14+'paraId')}
  for pid,name,anchor,label in root_rows:
   target=details if anchor is None else by[anchor]
   label=label or alltext(target)
   # On later native edits, actual main chapter titles come directly from paired heading.
   if name in ('FrontIndexChapter0','FrontIndexChapter1','FrontIndexChapter2','FrontIndexChapter3'):
    sib=target.getnext();assert sib is not None and sib.tag==W+'p';label=alltext(target).rstrip(': ')+': '+alltext(sib).strip().rstrip('.')
   entries.append(dict(pid=pid,name=name,target=target,label=label,level=1))
   for j,a in enumerate(children.get(name,[])):
    target=by[a];label=alltext(target).strip();assert label.startswith('القسم'),(a,label)
    name2='FrontIndexSection'+a
    pid2=f'{0x77E7A001+sum(e["level"]==2 for e in entries):08X}'
    assert pid2 not in used_ids or any(p.get(W14+'paraId')==pid2 for p in existing)
    entries.append(dict(pid=pid2,name=name2,target=target,label=label,level=2))
  assert len(entries)==26,len(entries)
  # On continuation section heading, the root mark precedes section mark
  # and points at the beginning of the actual continuation.
  expected={e['name']:e['target'] for e in entries}
  expected_codes={}
  for e in entries:expected_codes.setdefault(e['target'],set()).add((' TC "'+e['label']+r'" \f F \l '+str(e['level'])+' ').strip())
  original_marks=[]
  # Preserve all other native bookmark IDs and non-F fields. Remove only
  # existing F marks before deterministic reconstruction & exact clone repair.
  for p in r.iter(W+'p'):
   if p in existing:continue
   for inst in front_instr(p):
    original_marks.append({'anchor':p.get(W14+'paraId'),'instruction':inst.text})
    if (inst.text or '').strip() not in expected_codes.get(p,set()):remove_tc(p,inst)
  used_bids={int(x.get(W+'id')) for x in r.iter(W+'bookmarkStart')};nextid=max(used_bids,default=0)+1
  book_removed=[];book_added=[]
  # Remove accidental clones, move continuation bookmark without changing its id.
  for p in r.iter(W+'p'):
   for bs in list(p.findall(W+'bookmarkStart')):
    name=bs.get(W+'name')
    if name in expected and p is not expected[name]:
     if name=='FrontIndexChapter2Continuation':
      bid=bs.get(W+'id');remove_bookmark(p,bs);mark(expected[name],bid,name)
      book_removed.append({'name':name,'id':bid,'old_anchor':p.get(W14+'paraId'),'reason':'move front continuation to actual section3 start'})
      book_added.append({'name':name,'id':bid,'anchor':expected[name].get(W14+'paraId')})
     else:
      book_removed.append({'name':name,'id':bs.get(W+'id'),'old_anchor':p.get(W14+'paraId'),'reason':'duplicate front bookmark on unrelated copied title'})
      remove_bookmark(p,bs)
    elif name=='_Toc241424905' and p is not by['68CE48BF'] and p.get(W14+'paraId') in {x['anchor'] for x in original_marks if x['instruction'].strip().startswith('TC "توضيح المصطلحات')}:
     book_removed.append({'name':name,'id':bs.get(W+'id'),'old_anchor':p.get(W14+'paraId'),'reason':'cloned terms automatic TOC bookmark, legitimate original remains'})
     remove_bookmark(p,bs)
  for e in entries:
   target=e['target'];name=e['name'];hits=[x for x in target.findall(W+'bookmarkStart') if x.get(W+'name')==name]
   if not hits:
    bid=str(nextid);nextid+=1;mark(target,bid,name);book_added.append({'name':name,'id':bid,'anchor':target.get(W14+'paraId')})
   else:assert len(hits)==1
   desired=(' TC "'+e['label']+r'" \f F \l '+str(e['level'])+' ').strip()
   hits=[x for x in front_instr(target) if (x.text or '').strip()==desired]
   if not hits:append_tc(target,e['label'],e['level'])
   else:assert len(hits)==1
  # Title: keep pageBreakBefore and section carrier unchanged, center and larger heading.
  pp=title.find(W+'pPr')
  for c in list(title):
   if c is not pp:title.remove(c)
  sp=pp.find(W+'spacing');sp.set(W+'before','40');sp.set(W+'after','160')
  run(title,'المحتويات',size=40,bold=True,rtl=True)
  # Build only front rows; preserve cached old root labels (marked dirty);
  # new section results use em dash until measured, never guessed.
  for p in existing:body.remove(p)
  newrows=[]
  for i,e in enumerate(entries):
   cacheval=(actual_cache or {}).get(e['name'])
   if actual_cache:assert cacheval is not None and str(cacheval).isdigit()
   page=str(cacheval) if cacheval is not None else existing_page(old_by_bookmark[e['name']]) if e['name'] in old_by_bookmark else '—'
   rp=row(e['pid'],e['name'],e['label'],page,e['level'],tabstop,i==0,i==len(entries)-1)
   body.insert(start+1+i,rp)
   newrows.append({'anchor':e['pid'],'target':e['target'].get(W14+'paraId'),'label':e['label'],'bookmark':e['name'],'level':e['level'],'cached_page':page,'cache_status':'actual_measurement' if actual_cache else ('prior_cached_stale_pending_refresh' if e['name'] in old_by_bookmark else 'pending_refresh')})
  # Built-in TOC styles govern a full Word field refresh. Existing detailed
  # rows have direct paragraph/run properties, so their XML is untouched.
  styles=E.fromstring(zin.read(STY));before_styles={}
  for lev in (1,2):
   style=next(s for s in styles.iter(W+'style') if s.get(W+'styleId')=='TOC'+str(lev));before_styles[str(lev)]=xml(style)
   pp=style.find(W+'pPr');ppr_geometry(pp,lev,tabstop)
   rp=style.find(W+'rPr')
   for key,val in [('b',int(lev==1)),('bCs',int(lev==1)),('sz',26 if lev==1 else 24),('szCs',26 if lev==1 else 24),('rtl',1)]:
    el=rp.find(W+key)
    if el is None:el=add(rp,key)
    el.set(W+'val',str(val))
   auto=style.find(W+'autoRedefine')
   if auto is not None:style.remove(auto)
  settings=E.fromstring(zin.read(SET));uf=settings.find(W+'updateFields');assert uf is not None;uf.set(W+'val','true')
  # Strict scope verification: all substantive text and native tables,
  # section geometry, notes/math, and every detailed row byte representation unchanged.
  now_outside=[(p.get(W14+'paraId'),alltext(p)) for p in r.iter(W+'p') if not (p.get(W14+'paraId') or '').startswith(('700C60','77E7A0'))]
  assert old_outside==now_outside,'text outside front changed'
  assert [xml(x) for x in old.iter(W+'sectPr')]==[xml(x) for x in r.iter(W+'sectPr')]
  assert [xml(x) for x in old.iter(W+'tbl')]==[xml(x) for x in r.iter(W+'tbl')]
  for tag in (W+'footnoteReference','{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath'):
   assert [xml(x) for x in old.iter(tag)]==[xml(x) for x in r.iter(tag)]
  assert [xml(x) for x in list(details.getparent())[1:]]==detailed_rows
  oldpr=Counter((x.text or '').strip() for x in old.iter(W+'instrText') if 'PAGEREF' in (x.text or ''))
  newpr=Counter((x.text or '').strip() for x in r.iter(W+'instrText') if 'PAGEREF' in (x.text or ''))
  assert oldpr<=newpr
  for e in entries:assert sum(x.get(W+'name')==e['name'] for x in r.iter(W+'bookmarkStart'))==1
  tc=[x.text for x in r.iter(W+'instrText') if (x.text or '').strip().startswith('TC "') and r'\f F' in (x.text or '')]
  assert len(tc)==len(entries) and len(set(tc))==len(entries)
  assert sum((x.text or '').strip()==CODE.strip() for x in r.iter(W+'instrText'))==1
  ids=[p.get(W14+'paraId') for p in r.iter(W+'p') if p.get(W14+'paraId')]
  assert len(ids)==len(set(ids))
  # report only legitimate F-field changes, cached rows, style/section scopes.
  changes={DOC:xmlout(r),STY:xmlout(styles),SET:xmlout(settings)}
  with ZipFile(dst,'w') as zout:
   zout.comment=zin.comment
   for item in zin.infolist():zout.writestr(copy(item),changes.get(item.filename,zin.read(item.filename)))
  with ZipFile(dst) as zout:
   assert zout.testzip() is None and zin.namelist()==zout.namelist()
   changed_parts=[k for k in zin.namelist() if zin.read(k)!=zout.read(k)]
   assert set(changed_parts)<={DOC,STY,SET}
  data={'source':str(src),'source_sha256':sha(src.read_bytes()),'output':str(dst),'output_sha256':sha(dst.read_bytes()),'changed_package_parts':changed_parts,'old_front_rows':len(existing),'new_front_rows':newrows,'old_F_TC_fields':original_marks,'new_F_TC_fields':tc,'bookmark_added':book_added,'bookmark_removed_or_moved':book_removed,'detailed_entries_preserved':206,'detailed_rows_sha256':sha(b''.join(detailed_rows)),'all_substantive_text_unchanged':True,'all_section_geometry_unchanged':True,'all_native_tables_unchanged':True,'all_footnote_and_math_elements_unchanged':True,'all_original_pagerrefs_retained':sum(oldpr.values()),'new_pagerrefs':sum(newpr.values()),'style_changes':{str(i):{'before_sha':sha(before_styles[str(i)]),'after_sha':sha(xml(next(s for s in styles.iter(W+'style') if s.get(W+'styleId')=='TOC'+str(i))))} for i in (1,2)},'tabstop_twips':tabstop,'content_width_twips':width,'field_refresh':'updateFields=true and native TC/PAGEREF dirty; no full-layout page claims until office refresh'}
  report.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
  print('PASS',len(entries),'front entries',len(book_removed),'clone/moved bookmark fixes',len(book_added),'added/moved',len(original_marks),'prior TC marks',sum(oldpr.values()),'old PAGEREF retained',sum(newpr.values()),'final')
if __name__=='__main__':main(*sys.argv[1:])
