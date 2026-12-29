import sys,io,hashlib,json,re,copy,collections,os
from proof_typography import normalize_proof, NOTE
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
W14='http://schemas.microsoft.com/office/word/2010/wordml'
M='http://schemas.openxmlformats.org/officeDocument/2006/math'
q=lambda k:'{'+W+'}'+k
local=lambda t:t.split('}')[-1]
C=collections.Counter()
def child(e,k): return e.find(q(k)) if e is not None else None
def put(e,k,props=None):
 t=child(e,k)
 if t is None:t=E.SubElement(e,q(k))
 t.attrib.clear()
 for n,v in (props or {}).items():t.set(q(n),str(v))
 return t
def clone_into(e,k,src):
 old=child(e,k)
 if src is None:
  if old is not None:e.remove(old)
  return
 new=copy.deepcopy(src)
 if old is not None:e.replace(old,new)
 else:e.append(new)
def setprops(e,k,src,add=True):
 t=child(src,k)
 if t is not None or add:clone_into(e,k,t)
def attr(e,k,default=None):return e.get(q(k),default) if e is not None else default
def txt(p):return ''.join(t.text or '' for t in p.iter(q('t')))
def simple(el):return None if el is None else (local(el.tag),tuple(sorted((local(k),v) for k,v in el.attrib.items())),tuple(simple(c) for c in el))
def styleid(p):return attr(child(child(p,'pPr'),'pStyle'),'val','Normal')
def context(p):
 if p.getparent().tag==q('body'):return 'body'
 for a in p.iterancestors():
  if a.tag==q('tc'):return 'cell'
 return 'other'
def font(r,face='Amiri',size=24,size_cs=27,spacing=-8,regular=True,rtl=True):
 rf=child(r,'rFonts')
 if rf is None:
  rf=E.Element(q('rFonts'));r.insert(0,rf)
 for a in list(rf.attrib):
  if local(a)!='hint':del rf.attrib[a]
 for k in ('ascii','hAnsi','cs','eastAsia'):rf.set(q(k),face)
 if regular:
  put(r,'b',{'val':'0'});put(r,'bCs',{'val':'0'})
 if size is not None:put(r,'sz',{'val':size})
 if size_cs is not None:put(r,'szCs',{'val':size_cs})
 if spacing is not None:put(r,'spacing',{'val':spacing})
 if rtl:put(r,'rtl')
 return r
def rpr(el):
 r=child(el,'rPr')
 if r is None:
  r=E.Element(q('rPr')); el.insert(0,r) if el.tag==q('r') else el.append(r)
 return r
def ppr(p):
 pp=child(p,'pPr')
 if pp is None:pp=E.Element(q('pPr'));p.insert(0,pp)
 return pp
# Formatting-only scalar keys; keep numPr, outlineLvl, sectPr, pStyle and bookmarks/fields.
P_KEYS=['keepNext','keepLines','pageBreakBefore','widowControl','pBdr','shd','tabs','spacing','ind','contextualSpacing','jc','textAlignment','snapToGrid','bidi','mirrorIndents','suppressAutoHyphens','wordWrap','kinsoku','overflowPunct','topLinePunct','autoSpaceDE','autoSpaceDN','suppressLineNumbers']
R_KEYS=['rFonts','b','bCs','i','iCs','caps','smallCaps','strike','dstrike','outline','shadow','emboss','imprint','color','spacing','w','kern','position','sz','szCs','highlight','u','effect','bdr','shd','fitText','rtl','cs','lang','eastAsianLayout','specVanish','oMath','vertAlign']
# preserve native text and identities, original code/refs, every semantic structure
def sem(root):
 h=hashlib.sha256()
 keep={q(k) for k in ('t','instrText','delText','delInstrText','fldChar','fldSimple','footnoteReference','endnoteReference','footnoteRef','endnoteRef','footnote','endnote','bookmarkStart','bookmarkEnd','commentRangeStart','commentRangeEnd','commentReference','hyperlink','br','cr','tab','sym','drawing','pict','object','numPr','numId','ilvl','gridSpan','vMerge','hMerge','p','tbl','tr','tc','sectPr')}
 for e in root.iter():
  if e.tag==q('tab') and e.getparent().tag==q('tabs'):continue
  if e.tag in keep or (isinstance(e.tag,str) and e.tag.startswith('{'+M+'}')):
   a={} if e.tag in {q('p'),q('tbl'),q('tr'),q('tc'),q('sectPr'),q('drawing'),q('pict')} else dict(e.attrib)
   if e.tag==q('p'):a={k:v for k,v in e.attrib.items() if local(k) in ('paraId','textId')}
   h.update(repr((e.tag,sorted(a.items()),e.text if e.tag in (q('t'),q('instrText'),q('delText'),q('delInstrText')) or e.tag.startswith('{'+M+'}') else '')).encode())
 return h.hexdigest()
def role(p):
 s=txt(p).strip(); pp=child(p,'pPr')
 if not s:return 'empty'
 if p.find('.//'+q('drawing')) is not None or p.find('.//'+q('pict')) is not None:return 'drawing'
 if any(c.tag==q('fldChar') for c in p.iter()):return 'field'
 if styleid(p)!='Normal':return 'style'
 if context(p)=='cell':
  if len(s)<15 and re.fullmatch(r'[\d٠-٩۰-۹\s.،()*/+−–-]+',s):return 'cell-num'
  return 'cell-text'
 if context(p)!='body':return 'other'
 if len(s)>=65 or (len(s)>=22 and (re.search(r'[.!؟؛:]$',s) or re.match(r'^(?:الجواب|اعتراض|الملحوظة|تنبيه|برهان|الرد)',s))):return 'prose'
 if child(pp,'pBdr') is not None:return 'prose'
 return 'short'
def setpara(p,refp,reg=None):
 pp=ppr(p); rp=child(refp,'pPr')
 if rp is None:return
 for k in P_KEYS:
  # keep page/rail boundary and explicit no-split controls, don't transfer foreign structural logic
  if k in ('keepNext','keepLines','pageBreakBefore','pBdr','tabs','widowControl') and child(pp,k) is not None and child(rp,k) is None:continue
  if k=='pBdr' and (child(pp,k) is None)!=(child(rp,k) is None):continue
  setprops(pp,k,rp)
 # Reference Normal itself inherits center/zero indents/55 after from docDefaults.
 # Since owner explicitly requires body direct traits on our Normal, materialize the
 # reference effective fallback in every matched role to stop front/cell indents leaking.
 if styleid(refp)=='Normal':
  if child(rp,'ind') is None:put(pp,'ind',{'left':'0','right':'0','firstLine':'0'})
  if child(rp,'jc') is None:put(pp,'jc',{'val':'center'})
  sp=child(pp,'spacing')
  if sp is None:sp=put(pp,'spacing',{'line':'280','lineRule':'auto','after':'55'})
  else:
   if attr(sp,'after') is None:sp.set(q('after'),'55')
   if attr(sp,'line') is None:sp.set(q('line'),'280');sp.set(q('lineRule'),'auto')
 prm=child(rp,'rPr')
 if prm is not None:
  got=rpr(pp)
  for k in R_KEYS:
   if k in ('vertAlign','oMath','specVanish'):continue
   setprops(got,k,prm)
  if reg:put(got,'b',{'val':'0'});put(got,'bCs',{'val':'0'})
def setrun(r,rr,reg=False):
 p=rpr(r); s=child(rr,'rPr')
 if s is None:return
 for k in R_KEYS:
  # never alter inline mathematical/semantic markers or intentional existing emphasis nonbold
  if k in ('oMath','specVanish','vertAlign','fitText','strike','dstrike','u','i','iCs','highlight') and child(p,k) is not None and child(s,k) is None:continue
  setprops(p,k,s)
 if reg:put(p,'b',{'val':'0'});put(p,'bCs',{'val':'0'})
P_ORDER='pStyle keepNext keepLines pageBreakBefore framePr widowControl numPr suppressLineNumbers pBdr shd tabs suppressAutoHyphens kinsoku wordWrap overflowPunct topLinePunct autoSpaceDE autoSpaceDN bidi adjustRightInd snapToGrid spacing ind contextualSpacing mirrorIndents suppressOverlap jc textDirection textAlignment textboxTightWrap outlineLvl divId cnfStyle rPr sectPr pPrChange'.split()
R_ORDER='rStyle rFonts b bCs i iCs caps smallCaps strike dstrike outline shadow emboss imprint noProof snapToGrid vanish webHidden color spacing w kern position sz szCs highlight u effect bdr shd fitText vertAlign rtl cs em lang eastAsianLayout specVanish oMath rPrChange'.split()
S_ORDER='headerReference footerReference footnotePr endnotePr type pgSz pgMar paperSrc pgBorders lnNumType pgNumType cols formProt vAlign noEndnote titlePg textDirection bidi rtlGutter docGrid printerSettings sectPrChange'.split()
def arrange(node,order):
 order_map={q(k):i for i,k in enumerate(order)}
 vals=list(node)
 # Unknown extension children maintain position at end; ordering is stable for repeats.
 seq=sorted(vals,key=lambda c:order_map.get(c.tag,len(order)))
 if seq!=vals:node[:]=seq
def normal_order(root):
 for p in root.iter(q('p')):
  if styleid(p)=='Heading3' or p.get('{'+W14+'}paraId')=='525B613A':continue
  pp=child(p,'pPr')
  if pp is not None:
   arrange(pp,P_ORDER)
   if child(pp,'rPr') is not None:arrange(child(pp,'rPr'),R_ORDER)
   if child(pp,'sectPr') is not None:arrange(child(pp,'sectPr'),S_ORDER)
  for r in p.iter(q('r')):
   rp=child(r,'rPr')
   if rp is not None:arrange(rp,R_ORDER)
 if root.tag==q('styles'):
  for s in root.findall(q('style')):
   if attr(s,'styleId') in ('Heading3','Heading3Char'):continue
   pp=child(s,'pPr'); rp=child(s,'rPr')
   if pp is not None:arrange(pp,P_ORDER)
   if rp is not None:arrange(rp,R_ORDER)
 if root.tag==q('document'):
  sec=root.find(q('body')).find(q('sectPr'))
  if sec is not None:arrange(sec,S_ORDER)
def xml(root):
 normal_order(root)
 return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
def normalization(src,out,template):
 with ZipFile(src) as z,ZipFile(template) as ref:
  d=E.fromstring(z.read('word/document.xml')); rd=E.fromstring(ref.read('word/document.xml'))
  b=d.find(q('body')); rb=rd.find(q('body'))
  sb=sem(d)
  # reference exact role map, unambiguous role-text mappings only
  refs=collections.defaultdict(list)
  refbody=collections.Counter(); refcells=collections.Counter()
  for p in rb.iter(q('p')):
   s=txt(p).strip(); rolep=role(p)
   if s:refs[(context(p),styleid(p),s)].append(p)
   if rolep=='prose':refbody[simple(child(p,'pPr'))]+=1
   if rolep=='cell-text' and len(s)>40:refcells[simple(child(p,'pPr'))]+=1
  common=refbody.most_common(1)[0][0]; proto=next(p for p in rb.iter(q('p')) if role(p)=='prose' and simple(child(p,'pPr'))==common)
  cp=refcells.most_common(1)[0][0]; cellproto=next(p for p in rb.iter(q('p')) if role(p)=='cell-text' and simple(child(p,'pPr'))==cp)
  print('prototypes',common,cp,flush=True)
  # style definitions. Preserve existing Heading3/Heading3Char in full; preserve original numbering links.
  st=E.fromstring(z.read('word/styles.xml')); rst=E.fromstring(ref.read('word/styles.xml'))
  clone_into(st,'docDefaults',child(rst,'docDefaults')); clone_into(st,'latentStyles',child(rst,'latentStyles'))
  sm={attr(x,'styleId'):x for x in st.findall(q('style'))}
  for r in rst.findall(q('style')):
   sid=attr(r,'styleId')
   if sid in ('Heading3','Heading3Char'):continue
   old=sm.get(sid); nex=copy.deepcopy(r)
   if old is not None:
    op=child(old,'pPr'); np=child(nex,'pPr')
    if op is not None and child(op,'numPr') is not None:
     if np is None:np=E.SubElement(nex,q('pPr'))
     clone_into(np,'numPr',child(op,'numPr'))
    st.replace(old,nex)
   else:st.append(nex)
   C['styles']+=1
  sm={attr(x,'styleId'):x for x in st.findall(q('style'))}
  normal=sm['Normal']; pp=child(normal,'pPr')
  # put user-requested actual body format at Normal style, not just disparate direct overrides.
  for k in ['spacing','ind','jc','snapToGrid']:
   if child(child(proto,'pPr'),k) is not None:clone_into(pp,k,child(child(proto,'pPr'),k))
  put(pp,'bidi')
  font(rpr(normal),size=24,size_cs=27)
  for sid in ('FootnoteText','FootnoteTextChar','FootnoteReference'):
   if sid in sm:font(rpr(sm[sid]),size=NOTE,size_cs=NOTE,spacing=None)
  # sections: preserve number starts and original section structure, source reference layout data.
  rsec=list(rb.iter(q('sectPr'))); secs=list(b.iter(q('sectPr')))
  assert len(secs)>=2 and len(rsec)>=2
  for idx,s in enumerate(secs):
   if idx==0:continue
   rs=rsec[1]
   for k in ('pgSz','pgMar','paperSrc','pgBorders','lnNumType','cols','formProt','vAlign','noEndnote','textDirection','bidi','rtlGutter','docGrid'):
    if child(rs,k) is not None:clone_into(s,k,child(rs,k))
   pg=child(s,'pgNumType'); rg=child(rs,'pgNumType')
   if rg is not None:
    if pg is None:pg=E.SubElement(s,q('pgNumType'))
    for key,value in rg.attrib.items():
     if local(key)!='start':pg.set(key,value)
   C['sections']+=1
  # Apply text formatting by actual matching context or reference role; maintain structure.
  # Owner-confirmed 130 Qabli locator subtitles and 82 internal labels are intentionally Normal outline9.
  owner_internal_subheads=set('04922646 06E2CEC6 2C99B224 3D7E7CE8 4C03DA2A 501D0E87 52F662AC 5861E1BC 5AEF043B 5CCF8562 61BE9C6F 62AFF312 69BCEF60 6A43B354 6ABDB067 6EF090B5 6FF70009 6FF7003D 6FFAC4F2 6FFC0001 6FFE0001 71B17313 75873598 76EB0020 76EB0040 76EB0060 76EB0080 76EB00A0 76EB0100 76EB0120 76EB0140 76EB0160 76EB0180 76EB01A0 76EB01C0 76EB01E0 76EB0200 76EB0220 76EB0240 76EB0260 76EB0280 76EB02A0 76EB02C0 76EB02E0 76EB0300 76EB0320 76EB0340 76EB0360 76EB0380 76EB03A0 76EB03C0 76EB03E0 76EB0400 76EB0420 76EB0440 76EB0460 76EB04A0 76EB04C0 76EB04E0 76EB0500 76EB0520 76EB0540 76EB0560 76EB0580 76EB05A0 76EB05C0 76EB05E0 76EB0600 76EB0620 76EB0640 76EB0660 76EB0680 76EB06A0 76EB06C0 76EB06E0 76EB0700 76EB0720 76EB0740 76EB0760 76EB0780 76EB07A0 76EB07C0 76EB0800 76EB0820 76EB0840 76EB0860 76EB0880 76EB08A0 76EB08C0 76EB08E0 76EB0900 76EB0920 76EB0940 76EB0960 76EB0980 76EB09A0 76EB09C0 76EB09E0 76EB0A00 76EB0A20 76EB0A40 76EB0A60 76EB0A80 76EB0AA0 76EB0AC0 76EB0AE0 76EB0B00 76EB0B20 76EB0B40 76EB0B60 76EB0B80 76EB0BA0 76EB0BC0 76EB0BE0 76EB0C00 76EB0C20 76EB0C40 76EB0C60 76EB0C80 76EB0CA0 76EB0CC0 76EB0CE0 76EB0D00 76EB0D20 76EB0D40 76EB0D60 76EB0D80 76EB0DA0 76EB0DC0 76EB0DE0 76EB0E00 76EB0E20 76EB0E40 76EB0E60 76EB0E80 76EB0EA0 76EB0EC0 76EB0EE0 76EB0F00 76EB0F20 76EB0F40 76EB0F60 76EB0FA0 76EB0FC0 76EB0FE0 76EB1000 76EB1020 76EB1040 76EB1060 76EB1080 76EB10A0 76EB10E0 76EB1100 7959F57C 7A4C0002 7AB90001 7AB90005 7AB90008 7AB90015 7AB9001D 7ACD0006 7AF10004 7AF1000A 7AF10015 7AF10100 7AF10200 7AF10204 7AF1020B 7AF1020F 7AF1021A 7AF10222 7AF10229 7AF10230 7AF10238 7D650003 7F9A0002 81CC8B70 8D9987BB 92650367 935451F0 A1B89A0C AA693EE9 BACC5E38 BF1FAFE8 C860041D C90DA973 CB2E90F0 D3550009 D3550010 D355001C D3550024 D3550034 D3550035 D3550042 D3550055 D355005F D355006B D355006D D3550070 D3550071 D3550078 D355007F D859E194 DDD3CEAC E41D3DFE ED8F50E4 EE528C7F EF2A714B F5AC21F8 F92B7D33 FAD935EF FF60B7D1'.split())
  for p in b.iter(q('p')):
   if p.get('{'+W14+'}paraId') in owner_internal_subheads:
    assert styleid(p)=='Normal' and attr(child(child(p,'pPr'),'outlineLvl'),'val')=='9'
    for r in p.iter(q('r')):
     if txt(r):font(rpr(r),size=24,size_cs=27,regular=True,spacing=-8)
    C['owner_internal_normal_labels_preserved']+=1;continue
   if p is b[0] or styleid(p)=='Heading3' or p.get('{'+W14+'}paraId')=='7EDC2910':
    C['heading3_or_cover_preserved']+=1;continue
   if any(a.tag==q('drawing') for a in p.iter()):C['drawing_paras_preserved']+=1;continue
   text=txt(p).strip()
   if p.get('{'+W14+'}paraId')=='700C6001':
    for r in p.iter(q('r')):
     if txt(r):
      rp=rpr(r);font(rp,size=40,size_cs=40,regular=False);put(rp,'b',{'val':'1'});put(rp,'bCs',{'val':'1'})
    C['owner_contents_title_bold']+=1
    continue
   if not text:
    C['empty_paras_preserved']+=1;continue
   rr=role(p); mt=refs.get((context(p),styleid(p),text),[])
   match=None
   if mt:
    # select only unique exact matches or all same formatting; avoid ambiguous repeated text
    if len(mt)==1 or len({simple(child(t,'pPr')) for t in mt})==1:match=mt[0]
    elif rr=='short' and (text in ('البرهان','البرهان:','المسلمات','المسلمات:','التعريفات','التعريفات:','التمهيد','تمهيد','ملحوظة','تنبيهات','ملحق الاعتراضات','ملحق الاعتراضات:') or text.startswith('القسم ')):
     vals=collections.Counter(simple(child(v,'pPr')) for v in mt)
     common_role=vals.most_common(1)[0][0];match=next(v for v in mt if simple(child(v,'pPr'))==common_role)
   reg=(rr=='prose' or rr=='cell-text' and len(text)>45) and styleid(p)=='Normal'
   # Owner-authorized real printed Arabic translation of the existing Kant epigraph;
   # formatting still follows the reference's exact Arabic epigraph, despite different text.
   if p.get('{'+W14+'}paraId')=='700B5012':
    refquote=list(rb[8].iter(q('p')))[1];setpara(p,refquote,False)
    ref_run=next(r for r in refquote.iter(q('r')) if txt(r))
    for r in p.iter(q('r')):
     if txt(r):setrun(r,ref_run,False)
    C['kant_epigraph_reference_style']+=1
    continue
   if match is not None:
    setpara(p,match,reg)
    ref_runs=collections.defaultdict(list)
    for r in match.iter(q('r')):
     if txt(r):ref_runs[txt(r)].append(r)
    for r in p.iter(q('r')):
     if not txt(r):continue
     cr=ref_runs.get(txt(r),[])
     if cr and (len(cr)==1 or len({simple(child(x,'rPr')) for x in cr})==1):setrun(r,cr[0],reg)
     elif reg:font(rpr(r),size=24 if rr=='prose' else None,size_cs=27 if rr=='prose' else None,spacing=-8)
    C['exact_text_role_match']+=1
   elif rr=='prose':
    setpara(p,proto,True)
    for r in p.iter(q('r')):
     if not txt(r):continue
     rp=rpr(r)
     if attr(child(rp,'rStyle'),'val')=='FootnoteReference':continue
     font(rp)
    C['reference_prose_role']+=1
   elif rr in ('cell-text','cell-num'):
    # Preserve proof-rail cell paragraph alignment and exact spacer-height settings;
    # Owner override: ordinary cell text inherits exact Normal body font; final native proof pass enforces every direct/implicit proof run.
    pp=ppr(p)
    sp=child(pp,'spacing')
    if len(text)>20 and rr=='cell-text' and not (sp is not None and attr(sp,'lineRule')=='exact' and int(attr(sp,'line','999'))<100):
     put(pp,'spacing',{'after':'0','line':'300','lineRule':'atLeast'})
    for obj in [pp]+list(p.iter(q('r'))):
     if obj.tag==q('r') and not txt(obj):continue
     rp=rpr(obj)
     rf=child(rp,'rFonts'); face=attr(rf,'cs',None)
     # titles/distinct Latin, symbols and technical text not forced to body 14
     if face in (None,'Lotus Light','Amiri','Traditional Arabic'):
      font(rp,size=24,size_cs=27,regular=(len(text)>45))
    C['reference_cell_role']+=1
   elif rr in ('short','other'):
    for r in p.iter(q('r')):
     if not txt(r):continue
     rp=rpr(r); rf=child(rp,'rFonts'); face=attr(rf,'cs',None)
     if face in (None,'Lotus Light'):
      existing_bold=child(rp,'bCs') is not None and attr(child(rp,'bCs'),'val','1')!='0' or child(rp,'b') is not None and attr(child(rp,'b'),'val','1')!='0'
      heading_like=existing_bold and (len(text)<65 or text.startswith(('القسم','البرهان','إشارة','التعريفات','المسلمات','ملحق','تمهيد')))
      font(rp,size=None if heading_like else 24,size_cs=None if heading_like else 27,regular=not heading_like)
    C['short_preserved_layout']+=1
   else:C['other_style_preserved']+=1
  proof_typography=normalize_proof(b);C.update(proof_typography['counts'])
  assert sem(d)==sb,('body semantic hash mismatch',sem(d),sb)
  results={'word/document.xml':xml(d),'word/styles.xml':xml(st)}
  # format footnotes and header/footer properties without importing any reference content.
  for name in z.namelist():
   if not re.fullmatch(r'word/(footnotes|endnotes|header[^/]*|footer[^/]*)\.xml',name):continue
   root=E.fromstring(z.read(name)); hash0=sem(root)
   if name.endswith(('footnotes.xml','endnotes.xml')):
    for p in root.iter(q('p')):
     if not txt(p).strip():continue
     pp=ppr(p); put(pp,'spacing',{'after':'60','line':'240','lineRule':'auto'});put(pp,'bidi')
     font(rpr(pp),size=NOTE,size_cs=NOTE,spacing=None)
     for r in p.iter(q('r')):
      if txt(r) or child(r,'footnoteRef') is not None or child(r,'endnoteRef') is not None:
       font(rpr(r),size=NOTE,size_cs=NOTE,spacing=None)
     C['note_paragraphs']+=1
   else:
    # Existing header content/fields preserved. Find exact matching reference header/footer text if unique.
    prefix='header' if '/header' in name else 'footer'; candidates=[k for k in ref.namelist() if re.fullmatch('word/'+prefix+r'[^/]*\.xml',k)]
    refps=collections.defaultdict(list)
    for k in candidates:
     ro=E.fromstring(ref.read(k))
     for p in ro.iter(q('p')):
      if txt(p).strip():refps[txt(p).strip()].append(p)
    for p in root.iter(q('p')):
     if p.find('.//'+q('drawing')) is not None:continue
     s=txt(p).strip(); opts=refps.get(s,[])
     if opts and (len(opts)==1 or len({simple(child(x,'pPr')) for x in opts})==1):
      setpara(p,opts[0],False)
      for r in p.iter(q('r')):
       tx=txt(r); rrs=[v for v in opts[0].iter(q('r')) if txt(v)==tx and tx]
       if len(rrs)==1:setrun(r,rrs[0],False)
      C['header_footer_exact_matches']+=1
     else:
      instr=''.join(v.text or '' for v in p.iter(q('instrText')))+' '.join(v.get(q('instr'),'') for v in p.iter(q('fldSimple')))
      if not s and not instr.strip():
       C['header_footer_empty_preserved']+=1
       continue
      refname='word/header4.xml' if re.search(r'\bPAGE\b',instr) or prefix=='footer' else 'word/header1.xml'
      refroot=E.fromstring(ref.read(refname))
      candidates_ref=[v for v in refroot.iter(q('p')) if txt(v).strip()]
      refp=candidates_ref[0] if candidates_ref else None
      if refp is not None:
       ref_run=next((v for v in refp.iter(q('r')) if txt(v).strip()),None)
       if ref_run is not None:
        # Dynamic STYLEREF and PAGE field codes remain, actual font from matching reference role.
        # Keep own alignment of existing two-cell mirrored running header.
        for v in p.iter(q('r')):
         if txt(v).strip():setrun(v,ref_run,False)
        C['header_footer_reference_role']+=1
       else:C['header_footer_unmatched']+=1
      else:C['header_footer_unmatched']+=1
   assert sem(root)==hash0,name
   results[name]=xml(root)
  # XML property schema order: preserve current sequence of all non-format nodes, order pPr/rPr allowed children.
  with ZipFile(out,'w') as w:
   for info in z.infolist():w.writestr(copy.copy(info),results.get(info.filename,z.read(info)))
  with ZipFile(out) as w:
   assert w.testzip() is None
   assert set(w.namelist())==set(z.namelist())
   diff=[n for n in z.namelist() if w.read(n)!=z.read(n)]
   assert set(diff)<=set(results)
  print(json.dumps({'source':str(src),'output':str(out),'reference':str(template),'counts':C,'proof_typography':proof_typography,'body_semantic_hash':sb,'changed_parts':diff,'source_sha256':hashlib.sha256(Path(src).read_bytes()).hexdigest(),'output_sha256':hashlib.sha256(Path(out).read_bytes()).hexdigest(),'geometry_pending':True,'visual_pending':True,'unmatched_header_footer_pending':bool(C['header_footer_unmatched'])},ensure_ascii=False,indent=2))
if __name__=='__main__':normalization(*sys.argv[1:4])
