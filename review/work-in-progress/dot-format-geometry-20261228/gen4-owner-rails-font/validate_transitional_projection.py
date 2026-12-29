#!/usr/bin/env python3
"""Official ECMA-376 transitional XSD diagnostic of actual Word parts. Validation-only copy projects declared MC Ignorable attrs/unknown elements, never changes input Word."""
import sys,json,collections,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
M='{http://schemas.openxmlformats.org/markup-compatibility/2006}';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';p=Path(__file__).parent;schema=E.XMLSchema(E.parse(str(p/'xsd/wml.xsd')))
src=Path(sys.argv[1]);out=Path(sys.argv[2]);partnames=sys.argv[3:] or ['word/document.xml','word/footnotes.xml','word/styles.xml','word/settings.xml','word/numbering.xml'];known={E.parse(str(x)).getroot().get('targetNamespace') for x in (p/'xsd').glob('*.xsd')};records={}
with ZipFile(src)as z:
 for part in partnames:
  if part not in z.namelist():continue
  root=E.fromstring(z.read(part));ignorable=set();counts=collections.Counter()
  for e in root.iter():
   for prefix in e.get(M+'Ignorable','').split():
    if prefix in e.nsmap:ignorable.add(e.nsmap[prefix])
  for e in root.iter():
   if not isinstance(e.tag,str):continue
   for k in list(e.attrib):
    ns=E.QName(k).namespace
    if ns==M[1:-1] or ns in ignorable and ns not in known:del e.attrib[k];counts['ignorable_attrs']+=1
  # Only unsupported declared ignorable nodes not selected by MC are removed from projection;
  # retain actual MC AlternateContent as diagnostic if present (not blanket deletion).
  for e in list(root.iter()):
   if not isinstance(e.tag,str):continue
   ns=E.QName(e).namespace
   if ns in ignorable and ns not in known and e.getparent()is not None:e.getparent().remove(e);counts['ignorable_elements']+=1
  ok=schema.validate(root);errs=list(schema.error_log);group=collections.Counter(e.message for e in errs);records[part]={'pass':ok,'error_count':len(errs),'projected':dict(counts),'groups':dict(group),'first_40_detail':[str(e)for e in errs[:40]]};print(part,ok,len(errs),'groups',len(group),flush=True);del root,errs;import gc;gc.collect()
out.write_text(json.dumps({'source_sha':hashlib.sha256(src.read_bytes()).hexdigest(),'official_schema_url':'https://ecma-international.org/wp-content/uploads/ECMA-376-4_5th_edition_december_2016.zip','projection_validation_only':True,'parts':records},ensure_ascii=False,indent=2))
