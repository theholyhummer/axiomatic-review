"""Owner override: every native logical proof text run uses the actual reference
body typography (Amiri regular, Latin 12pt, complex-script 13.5pt, spacing -8).
11.5pt belongs only to actual footnotes/footnote reference typography. Preserve
semantic math/superscript fields, Heading3, native rails/content and drawing paths.
No character fit/shrink; use at-least reference body line height and expanding rows.
"""
import re,collections
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}';q=lambda k:W+k
A14='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
BODY_LATIN=24;BODY_ARABIC=27;NOTE=23;BODY_LINE=382;SPACING=-8
KNOWN_PROOF=re.compile(r'(?:Fitch|DivisionBranchProof|ExhaustiveDivision|DivisionContinuationPair|DivisionContinuationProof|ContinuationPair|ContinuationProof)|^(?:FITRA|HUS-|PHYS-|SPINOZA-|Ibn|Qarian|W\d|CauseSignal|SensoryCausalModel)')
PRESENTATION=re.compile(r'^(?:Chapter.*SectionsOverview|ChapterOpenerNative|KantEpigraphFrame|KantPhotoBotanicalFrame)$')
def child(e,k):return e.find(q(k))if e is not None else None
def val(e,k='val',d=None):return e.get(q(k),d)if e is not None else d
def put(e,k,props):
 x=child(e,k)
 if x is None:x=E.SubElement(e,q(k))
 x.attrib.clear()
 for n,v in props.items():x.set(q(n),str(v))
 return x
def txt(e):return ''.join(x.text or''for x in e.iter(q('t')))
def caption(t):return val(child(child(t,'tblPr'),'tblCaption'),d='')or''
def ps(p):return val(child(child(p,'pPr'),'pStyle'),d='Normal')or'Normal'
def is_drawing_text(p):return any(x.tag in [q('drawing'),q('pict'),q('txbxContent')]for x in p.iterancestors())
def actual_rail(e):return e is not None and val(e)not in('nil','none','0')
def unnamed_proof(t):
 # Identify actual native blank assumption rail cells, not decorative table borders.
 for row in t.findall(q('tr')):
  cs=row.findall(q('tc'))
  if len(cs)<2:continue
  last=cs[-1];s=txt(last).strip()
  if not s or not any(p.get(A14)for p in last.iter(q('p'))):continue
  for c in cs[:-1]:
   ct=txt(c).strip();b=child(child(c,'tcPr'),'tcBorders')
   if (not ct or re.fullmatch(r'[\d٠-٩۰-۹\s.،()]+',ct))and actual_rail(child(b,'right')):
    if re.match(r'^\s*[\d٠-٩۰-۹]+\s',s)or any(k in s for k in ['فرض','حصر','بالاستناد','الخطوة','التعريف','برهان','م١','م1']):return True
 return False
def proof_tables(root):
 out=set();classified={};unknown=[]
 for t in root.iter(q('tbl')):
  c=caption(t)
  if 'DivisionConnector'in c or PRESENTATION.match(c):continue
  if KNOWN_PROOF.search(c)or unnamed_proof(t):
   out.add(t);classified[c or '<unnamed actual rail>']=classified.get(c or '<unnamed actual rail>',0)+1
  elif c:unknown.append(c)
 return out,classified,sorted(set(unknown))
def proof_para(p,tables):
 if ps(p)in('Heading3','Heading3Char')or is_drawing_text(p)or not txt(p).strip()or any(x.tag in [q('drawing'),q('pict')]for x in p.iter()):return False
 if any(t in tables for t in p.iterancestors(q('tbl'))):return True
 # Paragraph-native Fitch rails outside tables: detect genuine rail edge and
 # proof text, excluding decorative borders and titles.
 pp=child(p,'pPr');bd=child(pp,'pBdr');s=txt(p).strip()
 return ps(p)=='Normal'and bd is not None and any(actual_rail(child(bd,k))for k in ('left','right','bottom'))and (re.match(r'^\s*[\d٠-٩۰-۹]+\s',s)or any(v in s for v in ('فرض','حصر','بالاستناد','الخطوة','البرهان')))
def rpr(el):
 x=child(el,'rPr')
 if x is None:x=E.Element(q('rPr'));el.insert(0,x)if el.tag==q('r')else el.append(x)
 return x
def note_marker(r):
 p=child(r,'rPr');return val(child(p,'rStyle')) in ('FootnoteReference','EndnoteReference')or any(child(r,k)is not None for k in ('footnoteReference','endnoteReference','footnoteRef','endnoteRef'))
def proof_run_format(rp,*,face='Amiri',is_math=False):
 rf=child(rp,'rFonts')
 if rf is None:rf=E.Element(q('rFonts'));rp.insert(0,rf)
 # Math font retained for actual mathematical-symbol runs; ordinary Arabic/Latin
 # proof text gets exactly reference body face. Theme/alternate font attrs removed.
 for a in list(rf.attrib):
  if E.QName(a).localname!='hint':del rf.attrib[a]
 for k in ('ascii','hAnsi','cs','eastAsia'):rf.set(q(k),face)
 for k,v in [('b','0'),('bCs','0'),('spacing',str(SPACING)),('sz',str(BODY_LATIN)),('szCs',str(BODY_ARABIC))]:put(rp,k,{'val':v})
 put(rp,'rtl',{})
 # Native fitText, proportional character scaling and artificial kern overrides
 # would make the nominal font size misleading. No change to vertAlign/subscript.
 for k in ['fitText','w','kern']:
  x=child(rp,k)
  if x is not None:rp.remove(x)
 return rp

def is_math_symbol_run(r):
 rp=child(r,'rPr');rf=child(rp,'rFonts');face=val(rf,'cs')or val(rf,'ascii')or'';s=txt(r)
 return ('Math'in face or face in ('Symbol','STIX Two Math','STIXGeneral'))and not re.search(r'[\u0600-\u06ff]',s)
def normalize_proof(root):
 tables,classified,unknown=proof_tables(root);C=collections.Counter();scope_ids=[];proof_paras=set()
 for p in root.iter(q('p')):
  if not proof_para(p,tables):continue
  proof_paras.add(p);C['owner_proof_paragraphs']+=1
  if p.get(A14):scope_ids.append(p.get(A14))
  pp=child(p,'pPr')
  if pp is None:pp=E.Element(q('pPr'));p.insert(0,pp)
  proof_run_format(rpr(pp));sp=child(pp,'spacing')
  if sp is None:sp=E.SubElement(pp,q('spacing'))
  # Reference body is 382 twips exact. Proof lines need the same minimum but
  # must expand for actual tall Arabic glyphs and equations; preserve local
  # table step separation (after/before) and native rail topology.
  sp.set(q('line'),str(BODY_LINE));sp.set(q('lineRule'),'atLeast')
  if val(sp,'after') is None:sp.set(q('after'),'0')
  for r in p.iter(q('r')):
   if not txt(r).strip()or note_marker(r)or any(a.tag.startswith(M)for a in r.iterancestors()if isinstance(a.tag,str)):continue
   # Do not touch nested textboxes or drawing captions embedded in the proof.
   if any(x.tag in [q('drawing'),q('pict'),q('txbxContent')]for x in r.iterancestors()):continue
   math=is_math_symbol_run(r);rf=child(child(r,'rPr'),'rFonts');face=val(rf,'cs')or val(rf,'ascii')or'Cambria Math' if math else'Amiri'
   proof_run_format(rpr(r),face=face,is_math=math);C['owner_proof_text_runs']+=1
   if math:C['owner_proof_math_symbol_font_preserved']+=1
  # Native text-bearing cells and rows must expand; only blank connector and
  # explicit thin geometry spacer rows keep exact heights.
  tc=next(p.iterancestors(q('tc')),None)
  if tc is not None:
   cp=child(tc,'tcPr')
   for k in ('tcFitText','noWrap'):
    x=child(cp,k)
    if x is not None:cp.remove(x);C['owner_proof_cell_no_shrink']+=1
   tr=next(p.iterancestors(q('tr')),None);pr=child(tr,'trPr');ht=child(pr,'trHeight')
   if ht is not None and val(ht,'hRule')=='exact':ht.set(q('hRule'),'atLeast');C['owner_proof_rows_expand']+=1
 # 11.5pt must only denote footnote typography. Exact reference matches in
 # ordinary non-proof tables formerly imported szCs23: minimally repair those
 # without altering intentional separate heading, quote, diagram or caption size.
 for p in root.iter(q('p')):
  if p in proof_paras or ps(p) in ('Heading3','Heading3Char'):continue
  objects=[];pp=child(p,'pPr');pr=child(pp,'rPr')
  if pr is not None:objects.append((None,pr))
  for r in p.iter(q('r')):
   if note_marker(r):continue
   rp=child(r,'rPr')
   if rp is not None:objects.append((r,rp))
  for r,rp in objects:
   sz=child(rp,'sz');cs=child(rp,'szCs');a=val(sz);b=val(cs)
   if a!=str(NOTE)and b!=str(NOTE):continue
   # Existing role size wins when explicit and not body-sized; e.g. quote 16pt
   # with inherited 11.5pt Arabic becomes coherent 16pt. Otherwise body 12/13.5.
   rf=child(rp,'rFonts');face=val(rf,'cs')or'Amiri';intent=a if a and a not in ('23','24')else None
   if a==str(NOTE):
    target=b if b and b not in ('23','27')else str(BODY_LATIN);put(rp,'sz',{'val':target});C['owner_non_note_11_5_removed']+=1
   if b==str(NOTE):
    target=intent or (str(BODY_ARABIC)if face in ('Amiri','Lotus Light','Traditional Arabic')and not is_drawing_text(p) else str(BODY_LATIN));put(rp,'szCs',{'val':target});C['owner_non_note_11_5_removed']+=1
 return {'counts':dict(C),'proof_table_count':len(tables),'caption_inventory':classified,'unclassified_nonproof_named_captions':unknown,'proof_anchor_count':len(set(scope_ids))}
