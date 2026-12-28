#!/usr/bin/env python3
"""Embed exact locally obtained Khatt Thuluthy Samt editable face only in user's Word.
No standalone font distribution; all source font records, assets, content/relationships preserved."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from fontTools.ttLib import TTFont
import argparse,hashlib,uuid,copy,json,io
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';PR='{http://schemas.openxmlformats.org/package/2006/relationships}';CT='{http://schemas.openxmlformats.org/package/2006/content-types}'
F='word/fontTable.xml';FR='word/_rels/fontTable.xml.rels';C='[Content_Types].xml';h=lambda x:hashlib.sha256(x).hexdigest();NAME='خط الثلثي الصمت'
p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('font',type=Path);p.add_argument('output',type=Path);a=p.parse_args();assert a.source!=a.output and not a.output.exists()
raw=a.font.read_bytes();assert h(raw)=='eec231c282e6eaca00b795b2edba91264344ab7fa243b4691ef3b713a09b3648'
ft=TTFont(io.BytesIO(raw));assert ft['OS/2'].fsType==8 and NAME in [n.toUnicode() for n in ft['name'].names if n.nameID==1]
cmap=set(ft.getBestCmap());guide=json.loads((Path(__file__).parent/'opener_manifest.json').read_text());assert all(ord(c)in cmap for row in guide for c in row['title'] if not c.isspace())
# Deterministic key derived from exact known font SHA. OOXML font obfuscation XOR per ECMA-376.
key=uuid.uuid5(uuid.NAMESPACE_URL,'owner-embedded-thuluth:'+h(raw));mask=key.bytes[::-1];blob=bytearray(raw)
for i in range(32):blob[i]^=mask[i%16]
blob=bytes(blob);rid='rIdOwnerChapterThuluth';part='word/fonts/owner-chapter-thuluth.odttf'
with ZipFile(a.source)as z:
 ftroot=E.fromstring(z.read(F));rs=E.fromstring(z.read(FR))if FR in z.namelist() else E.Element(PR+'Relationships',nsmap={None:PR[1:-1]});ct=E.fromstring(z.read(C))
 oldft=h(E.tostring(ftroot,method='c14n',exclusive=True));oldrs=h(E.tostring(rs,method='c14n',exclusive=True))
 assert all(r.get('Id')!=rid for r in rs) and part not in z.namelist()
 face=next((f for f in ftroot if f.get(W+'name')==NAME),None);created=face is None
 if created:
  face=E.SubElement(ftroot,W+'font',{W+'name':NAME});E.SubElement(face,W+'altName',{W+'val':'Khatt Thuluthy Samt'})
 assert face.find(W+'embedRegular')is None
 e=E.SubElement(face,W+'embedRegular',{R+'id':rid,W+'fontKey':'{'+str(key).upper()+'}'})
 rel=E.SubElement(rs,PR+'Relationship',Id=rid,Type=R[1:-1]+'/font',Target=part[5:])
 ext=next((x for x in ct if x.tag==CT+'Default'and x.get('Extension')=='odttf'),None)
 if ext is None:E.SubElement(ct,CT+'Default',Extension='odttf',ContentType='application/vnd.openxmlformats-officedocument.obfuscatedFont')
 changes={F:E.tostring(ftroot,encoding='UTF-8',xml_declaration=True,standalone=True),FR:E.tostring(rs,encoding='UTF-8',xml_declaration=True,standalone=True),C:E.tostring(ct,encoding='UTF-8',xml_declaration=True,standalone=True),part:blob}
 if created:ftroot.remove(face)
 else:face.remove(e)
 rs.remove(rel);assert h(E.tostring(ftroot,method='c14n',exclusive=True))==oldft and h(E.tostring(rs,method='c14n',exclusive=True))==oldrs
 with ZipFile(a.output,'w')as o:
  o.comment=z.comment
  for i in z.infolist():o.writestr(copy.copy(i),changes.get(i.filename,z.read(i.filename)))
  for n,v in changes.items():
   if n not in z.namelist():o.writestr(n,v)
 with ZipFile(a.output)as o:assert o.testzip()is None and all(o.read(k)==z.read(k)for k in z.namelist()if k not in changes)
 result={'source_sha':h(a.source.read_bytes()),'candidate_sha':h(a.output.read_bytes()),'actual_font_sha':h(raw),'internal_family':NAME,'fsType':8,'all_title_characters_covered':True,'embed_role':'Regular; synthetic bold in title runs','existing_records_preserved':True,'all_manuscript_content_parts_exact':True,'font_part':part,'font_key':str(key),'obfuscated_sha':h(blob)}
 a.output.with_suffix('.thuluth.json').write_text(json.dumps(result,ensure_ascii=False,indent=2));print(json.dumps(result,ensure_ascii=False))
