import hashlib,json,re,zipfile
from pathlib import Path
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'; A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
sources={'author':Path('recovery/source-r2.docx'),'reviewed':Path('recovery/r2-reviewed.docx'),'broad':Path('root-no-deferral/broad-native-pilot.docx')}
P=Path('bookproofs-w31-35')
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def file_sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024**2),b''):h.update(b)
 return h.hexdigest()
digits=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
def genre(s):
 t=s.strip().translate(digits)
 if not t:return 'empty'
 if re.match(r'^الوصل\s*\d+\s*$',t):return 'chapter'
 if re.match(r'^(القسم|الفرع|الفصل|الباب|تمهيد|إشارة|اشارة|تنبيه|تنويه|ملحق|تعريف\s*\(|البرهان)',t):return 'heading-or-signal'
 if re.match(r'^اعتراض',t):return 'objection'
 if re.match(r'^(الجواب|جواب|الرد|رد |جواب الرد)',t):return 'reply'
 if re.match(r'^م\s*\d',t):return 'premise'
 if re.match(r'^ت\s*\d',t):return 'definition'
 if re.match(r'^\d+(\s|[.)،:]|$)',t):return 'proof-step'
 if t.startswith('المبرهنة') or t.startswith('المسلمات'):return 'heading-or-signal'
 return 'prose'
def extract(p):
 rows=[];chapter=None;entered=False; idx=-1
 with zipfile.ZipFile(p) as z:
  for _,el in E.iterparse(z.open('word/document.xml'),tag=W+'p'):
   idx+=1; id=el.get(A);t=''.join(n.text or '' for n in el.iter(W+'t'));norm=t.strip().translate(digits)
   headings={'1A18E8E9':31,'30C0C9D0':32,'32CE638D':33,'382D872D':34,'7576D546':35,'73DA6216':36}
   if id in headings:
    k=headings[id]
    if 31<=k<=35:
     chapter=k;entered=True
    elif k==36 and entered:break
   if entered and chapter is not None:
    # Include all native rows but distinguish rail cells lacking paraId and text.
    tbl=el.getparent()
    in_table=any(a.tag==W+'tc' for a in el.iterancestors())
    style=el.find('./'+W+'pPr/'+W+'pStyle')
    notes=[n.get(W+'id') for n in el.iter(W+'footnoteReference')]
    links=[n.get(W+'anchor') or n.get('{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id') for n in el.iter(W+'hyperlink')]
    rows.append(dict(anchor=id,index=idx,chapter=chapter,text=t,sha256=sha(t),genre=genre(t),table=in_table,footnotes=notes,hyperlinks=links,equations=len(list(el.iter('{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath'))),style=style.get(W+'val') if style is not None else None))
   el.clear()
 return rows
prior=json.loads((P/'full-inventory.json').read_text()) if (P/'full-inventory.json').exists() else None
allrows={k:(prior['native_all'][k] if prior and k!='author' else extract(p)) for k,p in sources.items()}
assert all(allrows[k] for k in sources)
by={k:{r['anchor']:r for r in rs if r['anchor']} for k,rs in allrows.items()}
for k,rs in allrows.items():assert len(by[k])==sum(bool(r['anchor']) for r in rs),k
base=allrows['broad']
rows=[]
for r in base:
 if not r['anchor'] or not r['text'].strip():continue
 a=r['anchor'];q={'anchor':a,'chapter':r['chapter'],'genre':r['genre'],'broad':r,'reviewed':by['reviewed'].get(a),'author':by['author'].get(a),'status':'inventoried-pending-semantic-first-and-second'}
 rows.append(q)
extra={k:[r for r in rs if r['anchor'] and r['text'].strip() and r['anchor'] not in by['broad']] for k,rs in allrows.items() if k!='broad'}
summary={'sources':{k:{'filename':str(sources[k]),'sha256':file_sha(sources[k])} for k in sources},'chapter':{},'extra_author_reviewed_nonempty':{k:len(rs) for k,rs in extra.items()},'scope':'W31–35 inclusive, before W36 actual anchor, inventory only'}
from collections import Counter
for k in range(31,36):
 rr=[r for r in rows if r['chapter']==k]
 summary['chapter'][k]={'count_broad_text_anchors':len(rr),'count_author':sum(r['chapter']==k and bool(r['anchor']) and bool(r['text'].strip()) for r in allrows['author']),'count_reviewed':sum(r['chapter']==k and bool(r['anchor']) and bool(r['text'].strip()) for r in allrows['reviewed']),'broad_native_rows':sum(r['chapter']==k for r in base),'genre':dict(Counter(r['genre'] for r in rr)),'first':rr[0]['anchor'],'last':rr[-1]['anchor'],'footnote_refs':sum(len(r['broad']['footnotes']) for r in rr),'math_paras':sum(bool(r['broad']['equations']) for r in rr),'changed_from_author':sum(r['author'] is None or r['broad']['sha256']!=r['author']['sha256'] for r in rr),'changed_from_reviewed':sum(r['reviewed'] is None or r['broad']['sha256']!=r['reviewed']['sha256'] for r in rr)}
(P/'full-inventory.json').write_text(json.dumps({'summary':summary,'rows':rows,'nonempty_unmatched_earlier':extra,'native_all':allrows},ensure_ascii=False,separators=(',',':')))
(P/'inventory-summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2))
print(json.dumps(summary,ensure_ascii=False,indent=2))
