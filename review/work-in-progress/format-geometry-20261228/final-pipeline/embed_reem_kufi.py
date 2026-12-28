#!/usr/bin/env python3
"""Embed the official Reem Kufi OFL variable font's exact named Regular and Bold
static instances for Word portability. No font substitution, no manuscript edits.
Validate original font SHA, family, weight, licensing metadata, cmap, advance and
outlines of all Arabic heading glyphs before obfuscating the two static fonts."""
import argparse,hashlib,io,copy,json,uuid,unicodedata
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont
from fontTools.pens.recordingPen import DecomposingRecordingPen
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';P='{http://schemas.openxmlformats.org/package/2006/relationships}';CT='{http://schemas.openxmlformats.org/package/2006/content-types}'
q=lambda n:W+n;H=lambda b:hashlib.sha256(b).hexdigest()
NAME='Reem Kufi';F='word/fontTable.xml';FR='word/_rels/fontTable.xml.rels';C='[Content_Types].xml'
def ptcmp(a,b):
 if isinstance(a,(int,float))and isinstance(b,(int,float)):return abs(a-b)
 if isinstance(a,(tuple,list))and isinstance(b,(tuple,list)) and len(a)==len(b):return max([ptcmp(x,y)for x,y in zip(a,b)]+[0])
 if a==b:return 0
 return float('inf')
def txt(r):return ''.join(t.text or ''for t in r.iter(q('t')))
def main(a):
 raw=a.font.read_bytes();assert H(raw)=='33ead1986cd48c138c4d906c9e5a6341877268461f97623409a2014de1cd4aa4'
 vf=TTFont(io.BytesIO(raw));license=' '.join(n.toUnicode()for n in vf['name'].names if n.nameID in [13,14]);assert 'SIL Open Font License' in license and vf['OS/2'].fsType==0
 assert [(x.axisTag,x.minValue,x.defaultValue,x.maxValue)for x in vf['fvar'].axes]==[('wght',400.0,400.0,700.0)]
 with ZipFile(a.src)as z:
  dr=E.fromstring(z.read('word/document.xml'))
  cp=set();headings=0
  for p in dr.iter(q('p')):
   pp=p.find(q('pPr'));style=pp.find(q('pStyle'))if pp is not None else None
   if style is not None and style.get(q('val'))=='Heading3':headings+=1;cp.update(ord(c)for c in txt(p)if not c.isspace())
   for r in p.iter(q('r')):
    rp=r.find(q('rPr'));rf=rp.find(q('rFonts'))if rp is not None else None
    if rf is not None and NAME in rf.attrib.values():cp.update(ord(c)for c in txt(r)if not c.isspace())
  cmap=vf.getBestCmap();actual={v for v in cp if v in cmap};missing=sorted(cp-set(cmap));missing_arabic=[v for v in missing if 0x600<=v<=0x8ff and unicodedata.category(chr(v)) not in ('Cf','Cc')]
  assert not missing_arabic,missing_arabic
  rd=E.fromstring(z.read(F));rels=E.fromstring(z.read(FR));ct=E.fromstring(z.read(C));old_font=H(E.tostring(rd,method='c14n',exclusive=True));old_rel=H(E.tostring(rels,method='c14n',exclusive=True));changes={};records=[];created=[];relnew=[]
  face=next((x for x in rd if x.get(q('name'))==NAME),None)
  face_added=face is None
  if face_added:face=E.SubElement(rd,q('font'),{q('name'):NAME})
  for role,weight,sub in [('embedRegular',400,'Regular'),('embedBold',700,'Bold')]:
   assert face.find(q(role))is None
   static=instantiateVariableFont(vf,{'wght':weight},inplace=False,updateFontNames=True)
   assert 'fvar' not in static and static['OS/2'].fsType==0 and static['OS/2'].usWeightClass==weight
   names={i:{n.toUnicode()for n in static['name'].names if n.nameID==i}for i in [1,2,4,6]}
   assert names[1]=={NAME}and names[2]=={sub}
   assert static.getBestCmap()==cmap
   vg=vf.getGlyphSet(location={'wght':weight});sg=static.getGlyphSet()
   # Exact named instance, compare actual used glyph outlines and advance;
   # static glyf coordinates may quantize at 1 font unit.
   maxdelta=0;maxadvance=0
   for ch in actual:
    gn=cmap[ch];pa=DecomposingRecordingPen(vg);pb=DecomposingRecordingPen(sg);vg[gn].draw(pa);sg[gn].draw(pb)
    delta=ptcmp(pa.value,pb.value);advance=abs(vg[gn].width-sg[gn].width)
    maxdelta=max(maxdelta,delta);maxadvance=max(maxadvance,advance)
   assert maxdelta<=1.01 and maxadvance<=1.01,(weight,maxdelta,maxadvance)
   o=io.BytesIO();static.recalcTimestamp=False;static.save(o,reorderTables=True);data=o.getvalue()
   key=uuid.uuid5(uuid.NAMESPACE_URL,'owner-reem-kufi:'+H(raw)+':'+str(weight));mask=key.bytes[::-1];blob=bytearray(data)
   for i in range(32):blob[i]^=mask[i%16]
   rid='rIdOwnerReemKufi'+sub;part='word/fonts/owner-reem-kufi-'+sub.lower()+'.odttf'
   assert part not in z.namelist() and all(x.get('Id')!=rid for x in rels)
   e=E.SubElement(face,q(role),{R+'id':rid,q('fontKey'):'{'+str(key).upper()+'}',q('subsetted'):'0'});created.append(e)
   rr=E.SubElement(rels,P+'Relationship',Id=rid,Type=R[1:-1]+'/font',Target=part[5:]);relnew.append(rr);changes[part]=bytes(blob)
   records.append({'weight':weight,'named_instance':sub,'font_names':{i:sorted(v)for i,v in names.items()},'static_sha':H(data),'obfuscated_sha':H(blob),'font_key':str(key),'font_part':part,'fsType':0,'actual_used_glyph_count':len(actual),'max_outline_delta_font_units':maxdelta,'max_advance_delta_font_units':maxadvance})
  ext=next((x for x in ct if x.tag==CT+'Default'and x.get('Extension')=='odttf'),None);assert ext is not None
  changes[F]=E.tostring(rd,encoding='UTF-8',xml_declaration=True,standalone=True);changes[FR]=E.tostring(rels,encoding='UTF-8',xml_declaration=True,standalone=True)
  if face_added:rd.remove(face)
  else:
   for x in created:face.remove(x)
  for x in relnew:rels.remove(x)
  assert H(E.tostring(rd,method='c14n',exclusive=True))==old_font and H(E.tostring(rels,method='c14n',exclusive=True))==old_rel
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),changes.get(i.filename,z.read(i.filename)))
   for n,d in changes.items():
    if n not in z.namelist():w.writestr(n,d)
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k not in [F,FR])
  report={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'original_variable_sha':H(raw),'original_license':'SIL OFL 1.1; fsType 0','heading3_paragraphs':headings,'used_character_count':len(cp),'missing_non_arabic_codepoints':missing,'records':records,'all_existing_document_parts_exact':True,'font_table_relationship_inverse':True}
  a.out.with_suffix('.reem-kufi.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('font',type=Path);p.add_argument('out',type=Path);a=p.parse_args();assert not a.out.exists();main(a)
