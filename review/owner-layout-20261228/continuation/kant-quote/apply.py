from zipfile import ZipFile
from pathlib import Path
from lxml import etree as E
from xml.sax.saxutils import escape
import copy,re,json,hashlib,sys
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';K='http://schemas.microsoft.com/office/word/2010/wordml';q=lambda x:'{'+W+'}'+x
base,out=map(Path,sys.argv[1:3]);H=lambda x:hashlib.sha256(x).hexdigest()
quote='«ولما كانت الوحدة النسقية هي التي ترتفع بالمعرفة العادية الى مرتبة العلم، اي انها تبدل مجموعة من المعرفة الى نسق…»'
oldquote='«لأن الوحدة النسقية هي التي ترتقي بالمعرفة العادية إلى مرتبة العلم، أي تجعل من مجرد تجمعها سيستمًا…»'
cite='تعريب أحمد الشيباني، نقد العقل المجرد، ١٩٦٥، ص ٨٨١؛ نقلاً عن سنا صباح علي، «نقد النسق في الفلسفة المعاصرة»، ص ٥١١.'
newid='7EDC2910'
with ZipFile(base) as z:
 raw=z.read('word/document.xml')
 def locate(id):
  key=b':paraId="'+id.encode()+b'"';assert raw.count(key)==1,id
  k=raw.index(key);s=raw.rfind(b'<',0,k);tag=raw[s+1:raw.index(b' ',s)]
  assert tag.endswith(b':p');cl=b'</'+tag+b'>';e=raw.index(cl,k)+len(cl)
  return s,e,raw[s:e]
 s,e,old=locate('700B5012'); assert old.count(escape(oldquote).encode())==1
 new=old.replace(escape(oldquote).encode(),escape(quote).encode(),1)
 assert b':paraId="'+newid.encode()+b'"' not in raw
 # exact clone of native Arabic citation paragraph, with new paraId and adjusted citation size.
 root=E.fromstring(raw); p=root.xpath('//*[@w14:paraId="700B5012"]',namespaces={'w14':K})[0]
 p=copy.deepcopy(p);p.set('{'+K+'}paraId',newid)
 for k in list(p.attrib):
  if k.endswith('}textId'):p.set(k,newid)
 t=list(p.iter(q('t')));assert len(t)==1
 t[0].text=cite
 for rp in p.iter(q('rPr')):
  for k in ('rFonts','b','bCs','i','iCs','sz','szCs'):
   found=rp.find(q(k))
   if found is None:found=E.SubElement(rp,q(k))
   found.attrib.clear()
   if k=='rFonts':
    for face in ('ascii','hAnsi','cs'):found.set(q(face),'Amiri')
   else:found.set(q('val'),'20' if k.startswith('sz') else '0')
 # Reference quote is formatted in its containing table; preserve every existing para.
 extra=E.tostring(p,encoding='UTF-8',with_tail=False)
 a,b,src=locate('700B5013'); assert a>=e
 target=raw[:s]+new+raw[e:b]+extra+raw[b:]
 assert (target.replace(new,old,1).replace(extra,b'',1))==raw
 E.fromstring(target)
 with ZipFile(out,'w') as w:
  for i in z.infolist():w.writestr(copy.copy(i),target if i.filename=='word/document.xml' else z.read(i))
 with ZipFile(out) as w:assert all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 report={'source_sha256':H(base.read_bytes()),'target_sha256':H(out.read_bytes()),'old_para':'700B5012','new_source_para':newid,'old_quote':oldquote,'new_quote':quote,'citation':cite,'public_source':'https://eduj.uowasit.edu.iq/index.php/eduj/en/article/download/3335/2332#page=3','source_doi':'10.31185/eduj.Vol49.Iss2.3335','translator_edition_catalog':'https://www.dar-alturath.org/library/book/611','direct_primary_page_not_accessible':True,'quote_verified_as_secondary_transcription_of_published_translation':True,'all_other_parts_exact':True,'inverse_exact':True,'visual_pending':True}
 Path('kant-quote/report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
 print(json.dumps(report,ensure_ascii=False))
