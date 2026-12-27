from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,re,hashlib,sys
D=Path(__file__).parent;L=json.load(open(D/'w17-native-doctrine-ledger.json'));M=json.load(open(D/'model-final-manifest.json'));ids={r['id'] for r in M['original_rows']}|{r['id'] for r in L['entries']};W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';I=W+'id';sh=lambda s:hashlib.sha256(s.encode()).hexdigest();text=lambda p:''.join(t.text or '' for t in p.iter(W+'t'))
src=Path(sys.argv[1]) if len(sys.argv)>1 else D/'w17-18-native-insertion-pilot.docx'
with ZipFile(src) as z:
 root=E.fromstring(z.read('word/document.xml'));fn=E.fromstring(z.read('word/footnotes.xml'));ps={p.get(A):p for p in root.iter(W+'p') if p.get(A) in ids};assert len(ps)==417
 expected={r['id']:r['new_sha256'] for r in M['original_rows']}|{r['id']:r['sha256'] for r in L['entries']};assert all(sh(text(p))==expected[k] for k,p in ps.items())
 fids={p.get(A):p for p in fn.iter(W+'p') if p.get(A)};notes={n['paraId']:n for r in L['entries'] for n in r.get('footnotes',[])};assert all(sh(text(fids[k]))==n['sha256'] for k,n in notes.items())
 table_rows=[];hyp=[];unexpected=[];scopes=[];tabs={};
 for k,p in ps.items():
  s=text(p);tr=next(p.iterancestors(W+'tr'),None);tc=next(p.iterancestors(W+'tc'),None);tbl=next(p.iterancestors(W+'tbl'),None)
  hypmarker=bool(re.search(r'\(فرض (?:الخلف|الشق(?: الأول| المقابل للعينية)?|الاعتراض|الخارج عن الحصر|المغايرة)\)',s))
  if tr is not None:
   cells=tr.findall(W+'tc');active=[]
   for c in cells:
    b=c.find(W+'tcPr/'+W+'tcBorders');active.append([] if b is None else [E.QName(x).localname for x in b if x.get(W+'val')=='single'])
   ti=next((i for i,c in enumerate(cells) if p in c.iter(W+'p')),None)
   opening=bool(ti is not None and 'bottom' in active[ti]);rails=sum('right' in b for b in active[:ti] if ti is not None)
   row={'id':k,'cells':len(cells),'text_cell':ti,'active_borders':active,'opening':opening,'rails':rails,'hypothesis_marker':hypmarker,'text':s};table_rows.append(row);tabs.setdefault(hashlib.sha256(E.tostring(tbl.find(W+'tblPr'))).hexdigest(),0);tabs[hashlib.sha256(E.tostring(tbl.find(W+'tblPr'))).hexdigest()]+=1
   if hypmarker and not opening:hyp.append({'id':k,'reason':'explicit hypothesis marker without opening bottom rule in this row','text':s,'active':active})
   if opening and not hypmarker:unexpected.append({'id':k,'reason':'opening bottom rule without explicit marker; inspect implicit hypothesis','text':s})
  elif hypmarker:hyp.append({'id':k,'reason':'explicit hypothesis marker outside Fitch table','text':s})
 report={'candidate_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'body_text_sha_exact':len(ps),'native_footnote_text_sha_exact':len(notes),'scope_table_rows':len(table_rows),'hypothesis_marker_mismatches':hyp,'potential_openings':unexpected,'table_geometry_rows':table_rows,'note':'Diagnostic heuristic: explicit markers only; no automatic rewriting of logical scope. A flag may be an implicit branch or nested existing table; investigate before final approval.'};(D/(sys.argv[2] if len(sys.argv)>2 else 'native-fitch-audit.json')).write_text(json.dumps(report,ensure_ascii=False,indent=1));print('exact',len(ps),'notes',len(notes),'table rows',len(table_rows),'hypothesis flags',len(hyp),'openings',len(unexpected));
 for x in hyp:print(x['id'],x['reason'],x['text'][:140]);
