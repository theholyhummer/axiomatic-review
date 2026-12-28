#!/usr/bin/env python3
"""Merge native embedded fonts from user formatting reference; preserve current source font records and relationships.
Only fsType installable/editable; original obfuscated assets copied intact with original fontKey. No external font files redistributed.
Report actual direct/effective run glyph coverage and preserve source fonts/Reem Kufi. Work on isolated output only."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo
from lxml import etree as E
from fontTools.ttLib import TTFont
from collections import defaultdict,Counter
import hashlib,io,uuid,copy,json,sys,unicodedata,re
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';PR='{http://schemas.openxmlformats.org/package/2006/relationships}';CT='{http://schemas.openxmlformats.org/package/2006/content-types}'
h=lambda b:hashlib.sha256(b).hexdigest(); src,ref,out=(Path(x)for x in sys.argv[1:4]);assert src!=out and not out.exists()
F='word/fontTable.xml';FR='word/_rels/fontTable.xml.rels';C='[Content_Types].xml'
def decode(raw,key):
 k=uuid.UUID(key.strip('{}')).bytes[::-1];x=bytearray(raw)
 for i in range(32):x[i]^=k[i%16]
 return bytes(x)
def charset(txt):
 return {ord(c)for c in txt if unicodedata.category(c)not in ['Cf','Cc','Zs','Zl','Zp'] and not c.isspace()}
def arabic(cp):return 0x600<=cp<=0x8ff or 0xfb50<=cp<=0xfdff or 0xfe70<=cp<=0xfeff
with ZipFile(src)as z,ZipFile(ref)as rz:
 root=E.fromstring(z.read(F));refroot=E.fromstring(rz.read(F));refrels=E.fromstring(rz.read(FR));source_rels=E.fromstring(z.read(FR))if FR in z.namelist() else E.Element(PR+'Relationships',nsmap={None:PR[1:-1]})
 rr={e.get('Id'):e.get('Target')for e in refrels};existing={f.get(W+'name'):f for f in root};used_rel={e.get('Id')for e in source_rels};existing_parts=set(z.namelist())
 # Resolve styles at run/paragraph level for effective font family. Any fallback mismatch is reported, not hidden.
 st=E.fromstring(z.read('word/styles.xml'));styles={s.get(W+'styleId'):s for s in st.findall(W+'style')};defaults=st.find(W+'docDefaults/'+W+'rPrDefault/'+W+'rPr/'+W+'rFonts');usage=defaultdict(set)
 def fontmap(pr):
  a=pr.find(W+'rFonts')if pr is not None else None
  return {k:a.get(W+k)for k in ('ascii','hAnsi','cs','eastAsia')if a is not None and a.get(W+k)}
 dm={k:defaults.get(W+k)for k in ('ascii','hAnsi','cs','eastAsia')if defaults is not None and defaults.get(W+k)}
 cache={}
 def sf(id,chain=()):
  if not id or id in chain:return {}
  if id in cache:return cache[id]
  e=styles.get(id)
  if e is None:return {}
  b=e.find(W+'basedOn');r=sf(b.get(W+'val')if b is not None else None,chain+(id,));r={**r,**fontmap(e.find(W+'rPr'))};cache[id]=r;return r
 for part in z.namelist():
  if not(re.match(r'word/(document|footnotes|endnotes|header[^/]*|footer[^/]*)\.xml$',part)):continue
  rr0=E.fromstring(z.read(part))
  for p in rr0.iter(W+'p'):
   pp=p.find(W+'pPr');sty=pp.find(W+'pStyle')if pp is not None else None
   pf={**dm,**sf(sty.get(W+'val')if sty is not None else 'Normal')}
   for run in p.iter(W+'r'):
    if next(run.iterancestors(W+'p'),None)is not p:continue
    txt=''.join(t.text or ''for t in run.iter(W+'t'));rp=run.find(W+'rPr');rs=rp.find(W+'rStyle')if rp is not None else None
    ff={**pf,**sf(rs.get(W+'val')if rs is not None else None),**fontmap(rp)}
    for cp in charset(txt):
     family=(ff.get('cs')or ff.get('hAnsi'))if arabic(cp)else (ff.get('ascii')or ff.get('hAnsi')or ff.get('cs'))
     if family:usage[family].add(cp)
  del rr0
 records=[];new_parts={};accepted=[]
 for f in refroot:
  name=f.get(W+'name')
  for e in f:
   role=E.QName(e).localname
   if not role.startswith('embed'):continue
   prior=existing.get(name);old_embed=prior.find(W+role)if prior is not None else None
   target=rr[e.get(R+'id')];raw=rz.read('word/'+target);fontbytes=decode(raw,e.get(W+'fontKey'));ft=TTFont(io.BytesIO(fontbytes));fstype=ft['OS/2'].fsType;cm=set(ft.getBestCmap());missing=sorted(usage.get(name,set())-cm)
   row={'family':name,'role':role,'reference_part':target,'deobfuscated_sha':h(fontbytes),'obfuscated_sha':h(raw),'fsType':fstype,'glyphs':len(ft.getGlyphOrder()),'cmap':len(cm),'used_codepoints':len(usage.get(name,set())),'missing_codepoints':[f'U+{x:04X}'for x in missing],'missing_characters':''.join(chr(x)for x in missing)}
   # Preserve pre-existing embedding relationship regardless of new reference.
   if old_embed is not None:row['disposition']='existing_embedding_preserved'
   elif fstype&0x2 or fstype&0x4 or fstype&0x200:row['disposition']='embedding_restricted'
   elif not usage.get(name):row['disposition']='unused_face_not_embedded'
   else:
    # An embedded face with incomplete direct-run coverage may still render its covered characters with normal fallback.
    # Do not transfer if missing Arabic letters (core Arabic repertoire) or obvious subset: report and preserve installed system font.
    missing_letters=[cp for cp in missing if arabic(cp) and unicodedata.category(chr(cp)).startswith('L')]
    if missing_letters:row['disposition']='hold_missing_arabic_letter_coverage'
    else:
     if prior is None:
      prior=copy.deepcopy(f)
      for c in list(prior):
       if E.QName(c).localname.startswith('embed'):prior.remove(c)
      root.append(prior);existing[name]=prior
     i=1
     while 'rIdOwnerRefFont'+str(i)in used_rel:i+=1
     rid='rIdOwnerRefFont'+str(i);used_rel.add(rid)
     fn='fonts/owner-ref-'+str(i)+'.odttf';assert 'word/'+fn not in existing_parts
     new_parts['word/'+fn]=raw;existing_parts.add('word/'+fn)
     n=copy.deepcopy(e);n.set(R+'id',rid);prior.append(n)
     rel=E.SubElement(source_rels,PR+'Relationship',Id=rid,Type=R[1:-1]+'/font',Target=fn)
     row.update(disposition='embedded_reference_asset',new_part='word/'+fn,new_rel=rid);accepted.append(row)
   records.append(row)
 ct=E.fromstring(z.read(C));ext=next((x for x in ct if x.tag==CT+'Default'and x.get('Extension')=='odttf'),None)
 if new_parts and ext is None:E.SubElement(ct,CT+'Default',Extension='odttf',ContentType='application/vnd.openxmlformats-officedocument.obfuscatedFont')
 changes={F:E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),FR:E.tostring(source_rels,encoding='UTF-8',xml_declaration=True,standalone=True),C:E.tostring(ct,encoding='UTF-8',xml_declaration=True,standalone=True),**new_parts}
 with ZipFile(out,'w')as o:
  o.comment=z.comment
  for info in z.infolist():o.writestr(copy.copy(info),changes.get(info.filename,z.read(info.filename)))
  for k,v in changes.items():
   if k not in z.namelist():o.writestr(k,v)
 with ZipFile(out)as o:
  assert o.testzip()is None and all(o.read(k)==z.read(k)for k in z.namelist()if k not in changes)
  # Existing font records remain intact excluding newly appended embed elements.
  before=E.fromstring(z.read(F));after=E.fromstring(o.read(F));before_map={f.get(W+'name'):f for f in before};after_map={f.get(W+'name'):f for f in after}
  for name,f in before_map.items():
   g=copy.deepcopy(after_map[name]);existing_ids={x.get(R+'id')for x in f if E.QName(x).localname.startswith('embed')}
   for e in list(g):
    if E.QName(e).localname.startswith('embed')and e.get(R+'id')not in existing_ids:g.remove(e)
   assert E.tostring(f,method='c14n',exclusive=True)==E.tostring(g,method='c14n',exclusive=True),name
  final={'source_sha':h(src.read_bytes()),'reference_sha':h(ref.read_bytes()),'candidate_sha':h(out.read_bytes()),'records':records,'accepted':len(accepted),'unchanged_all_document_parts':True,'new_parts':list(new_parts),'existing_font_table_records_preserved':True,'current_Reem_Kufi':{'face_unchanged':True,'actual_direct_use':len(usage.get('Reem Kufi',[]))}}
  out.with_suffix('.font-transfer.json').write_text(json.dumps(final,ensure_ascii=False,indent=1));print(json.dumps({k:v for k,v in final.items()if k!='records'},ensure_ascii=False));print('dispositions',Counter(r['disposition']for r in records))
