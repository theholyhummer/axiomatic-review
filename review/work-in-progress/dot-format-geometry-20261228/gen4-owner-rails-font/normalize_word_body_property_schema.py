#!/usr/bin/env python3
"""Normalize only diagnosed WordprocessingML property ordering and invalid duplicated formatting metadata.
Official ECMA-376 Part 4 Transitional order; every native text/paraId/field/OMML/drawing preserved.
No paraId remapping; no rFonts hint=cs modification (documented electronic XSD omission).
Exact byte inverse of all edited raw XML spans. Fail closed for ambiguous duplicate semantics."""
import sys,re,json,hashlib,copy,collections
from pathlib import Path
from zipfile import ZipFile
from xml.parsers import expat
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';H=lambda b:hashlib.sha256(b).hexdigest()
source,out=map(Path,sys.argv[1:3]);assert not out.exists()
ORDER={
'pPr':'pStyle keepNext keepLines pageBreakBefore framePr widowControl numPr suppressLineNumbers pBdr shd tabs suppressAutoHyphens kinsoku wordWrap overflowPunct topLinePunct autoSpaceDE autoSpaceDN bidi adjustRightInd snapToGrid spacing ind contextualSpacing mirrorIndents suppressOverlap jc textDirection textAlignment textboxTightWrap outlineLvl divId cnfStyle rPr sectPr pPrChange'.split(),
'sdtPr':'rPr alias tag id lock placeholder temporary showingPlcHdr dataBinding label tabIndex equation comboBox date docPartObj docPartList dropDownList picture richText text citation group bibliography'.split(),
 'tcBorders':'top start left bottom end right insideH insideV tl2br tr2bl'.split(),
 'tcMar':'top start left bottom end right'.split(),
 'tblCellMar':'top start left bottom end right'.split(),
}
with ZipFile(source)as z:
 raw=z.read('word/document.xml');xp=expat.ParserCreate(namespace_separator='|');depth=0;stack=[];operations=[];counts=collections.Counter();warnings=[]
 def key(name):return name.removeprefix(W+'|') if name.startswith(W+'|')else None
 def finish_at(i,start):
  opening_end=raw.index(b'>',start)+1
  if raw[opening_end-2:opening_end]==b'/>':return opening_end
  assert raw[i:i+2]==b'</';return raw.index(b'>',i)+1
 def start(name,attrs):
  global depth
  i=xp.CurrentByteIndex;k=key(name)
  if stack and depth==stack[-1]['depth']+1:stack[-1]['active']={'name':k,'start':i}
  if k in ORDER:stack.append({'name':k,'depth':depth,'start':i,'children':[],'active':None})
  depth+=1
 def end(name):
  global depth
  depth-=1;i=xp.CurrentByteIndex;k=key(name)
  if stack and stack[-1]['depth']==depth and stack[-1]['name']==k:
   t=stack.pop();assert t['active']is None;cs=t['children'];tag=t['name']
   if cs and all(x['name']in ORDER[tag]for x in cs):
    # Nested property edits are not expected in actual diagnosed scopes; preserve exact descendants.
    assert all(cs[j]['end']<=cs[j+1]['start']for j in range(len(cs)-1))
    children=[(x['name'],raw[x['start']:x['end']])for x in cs];old=list(children);dups=collections.Counter(x[0]for x in children)
    for n,count in dups.items():
     if count<=1:continue
     vals=[b for k,b in children if k==n]
     if tag=='pPr' and n=='outlineLvl' and vals==[b'<w:outlineLvl w:val="2"/>',b'<w:outlineLvl w:val="9"/>'] and any(k=='pStyle'and b'val="Normal"'in b for k,b in children):
      children=[(k,b)for k,b in children if not(k==n and b==vals[0])];counts['duplicate_outline2_removed_keep_owner_outline9']+=1
     elif tag=='sdtPr' and n=='tag' and len(set(vals))==1 and b'ClassicDetailedTOC' in vals[0]:
      first=True;tmp=[]
      for k,b in children:
       if k==n and not first:continue
       if k==n:first=False
       tmp.append((k,b))
      children=tmp;counts['identical_duplicate_index_tag_removed']+=count-1
     else:warnings.append({'tag':tag,'child':n,'count':count,'offset':t['start'],'reason':'ambiguous duplicate preserved'})
    if tag=='tcMar':
     tmp=[]
     for k,b in children:
      if k=='bottom'and b==b'<w:bottom w:val="nil"/>':b=b'<w:bottom w:w="0" w:type="dxa"/>';counts['nil_margin_bottom_repaired_zero_dxa']+=1
      tmp.append((k,b))
     children=tmp
    ordered=sorted(children,key=lambda x:ORDER[tag].index(x[0]));
    if ordered!=children:counts[tag+'_child_order_repaired']+=1
    if ordered!=old:
     # All target direct children adjacent in source; no whitespace loss except exact metadata formatting.
     assert all(cs[j]['end']==cs[j+1]['start']for j in range(len(cs)-1)),(tag,'nonadjacent raw')
     s=cs[0]['start'];e=cs[-1]['end'];o=raw[s:e];n=b''.join(b for k,b in ordered);assert o!=n;operations.append((s,e,o,n,tag))
   elif cs and any(x['name']not in ORDER[tag]for x in cs):warnings.append({'tag':tag,'offset':t['start'],'reason':'unknown/extension direct child preserved','names':[x['name']for x in cs]})
  if stack and depth==stack[-1]['depth']+1:
   act=stack[-1]['active'];assert act is not None;act['end']=finish_at(i,act['start']);stack[-1]['children'].append(act);stack[-1]['active']=None
 xp.StartElementHandler=start;xp.EndElementHandler=end;xp.Parse(raw,True)
 assert not stack and operations
 # Existing cover anchor carries wp14:anchorId/editId under actual root alias ns5.
 # Preserve both attributes; declare their namespace ignorable as the native Word reference does.
 root_head=raw[:raw.index(b'<w:body')];old_mc=b'ns1:Ignorable="w14"';new_mc=b'ns1:Ignorable="w14 ns5"'
 if b'xmlns:ns5="http://schemas.microsoft.com/office/word/2010/wordprocessingDrawing"' in root_head and old_mc in root_head:
  assert root_head.count(old_mc)==1;loc=root_head.index(old_mc);operations.append((loc,loc+len(old_mc),old_mc,new_mc,'root-mc-Ignorable'));counts['root_wp14_alias_declared_ignorable']+=1
 operations.sort();assert all(operations[j][1]<=operations[j+1][0]for j in range(len(operations)-1)),'nested formatting repairs overlap; hold'
 arr=[];pos=0;newpos=0;inverse_ops=[];receipts=[]
 for s,e,o,n,tag in operations:
  assert raw[s:e]==o;seg=raw[pos:s];arr.extend([seg,n]);newpos+=len(seg);inverse_ops.append((newpos,newpos+len(n),n,o));newpos+=len(n);pos=e;receipts.append({'tag':tag,'old_offset':s,'new_offset':inverse_ops[-1][0],'old_sha':H(o),'new_sha':H(n)})
 arr.append(raw[pos:]);changed=b''.join(arr);parts=[];pos=0
 for s,e,n,o in inverse_ops:assert changed[s:e]==n;parts.extend([changed[pos:s],o]);pos=e
 parts.append(changed[pos:]);assert b''.join(parts)==raw
 expat.ParserCreate(namespace_separator='|').Parse(changed,True)
 with ZipFile(out,'w')as w:
  w.comment=z.comment
  for info in z.infolist():w.writestr(copy.copy(info),changed if info.filename=='word/document.xml'else z.read(info.filename))
 with ZipFile(out)as w:assert all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
rep={'source_sha':H(source.read_bytes()),'candidate_sha':H(out.read_bytes()),'official_transitional_property_order':True,'exact_document_raw_inverse':True,'all_other_zip_parts_exact':True,'counts':dict(counts),'changed_property_spans':len(operations),'ambiguous_or_extension_preserved':warnings,'records':receipts};out.with_suffix('.word-property-schema.json').write_text(json.dumps(rep,indent=2));print(json.dumps({k:v for k,v in rep.items()if k not in ('records','ambiguous_or_extension_preserved')},indent=2));print('preserved warnings',len(warnings))
