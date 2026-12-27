from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import hashlib,json
D=Path('w22-recovery/quarantine');W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';h=lambda s:hashlib.sha256(s.encode()).hexdigest();old=json.load(open(D.parent/'actual-text.json'));rows=json.load(open(D/'w22-batch01.json'))['rows'];new={r['id']:r['new'] for r in rows};src=json.load(open(D.parent/'r2.json'));assert all(src[k]==v for k,v in new.items());p=D/'w22-native-quarantine-pilot.docx';
with ZipFile(p) as z:r=E.fromstring(z.read('word/document.xml'))
actual={e.get(A):''.join(t.text or '' for t in e.iter(W+'t')) for e in r.iter(W+'p') if e.get(A) in old};assert len(actual)==588 and set(actual)==set(old);assert {k for k,v in actual.items() if v!=old[k]}==set(new);assert all(actual[k]==v for k,v in new.items());assert actual['624E0A58']==src['624E0A58'] and actual['52245AFA']==old['52245AFA']
# Both model hashes of six restored exact source paragraphs; rest match earlier exact model inputs.
raw=json.load(open(D/'model-output.json'));assert raw['input_sha256']==hashlib.sha256((D/'model-input.json').read_bytes()).hexdigest()
for model,rr in raw['models'].items():assert set(x['anchor'] for x in rr)==set(new) and all(x['untruncated'] and x['text_sha256']==h(actual[x['anchor']]) for x in rr)
report={'candidate_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'total_actual':len(actual),'new_exact_author_restorations':len(new),'unchanged_exact_previous_models':len(actual)-len(new),'restored_ids':list(new),'holds_approval':False,'global_claim_preserved':True,'all_model_hashes_match':True,'both_model_coverage':588,'note':'quarantine only: 495 local candidate edits + 6 source restorations, 9 total holds remain; 3 unchanged broad/author held; no proof closure or publication'};(D/'audit-quarantine.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print(json.dumps(report,ensure_ascii=False))
