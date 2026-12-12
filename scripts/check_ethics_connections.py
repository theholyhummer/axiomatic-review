#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f
import apply_chapter_four_sections as chapter_four_sections
ROOT=Path(__file__).resolve().parents[1]
W=f.W;P=f.P;DOC='word/document.xml';CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE';CAP='EthicsFitch'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789');AR=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
LEGACY_SIGNAL_FORMAL=ROOT/'formal/ZZZZEthicsReligiousSourceSignal.lean'
LEGACY_SIGNAL_SPEC=ROOT/'review/ethics-religious-source-signal.json'
def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x):return x.get(P) if x.tag==W+'p' else None
def style(p):
 q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val') if q is not None else None
def table_caption(p):
 x=p.getparent()
 while x is not None and x.tag!=W+'tbl':x=x.getparent()
 if x is None:return None
 c=x.find(W+'tblPr/'+W+'tblCaption');return c.get(W+'val') if c is not None else None
def main():
 assert not LEGACY_SIGNAL_FORMAL.exists(),LEGACY_SIGNAL_FORMAL
 assert not LEGACY_SIGNAL_SPEC.exists(),LEGACY_SIGNAL_SPEC
 ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
 source=(ROOT/'formal/ZZZZChapterFour47To55.lean').read_text(encoding='utf-8')
 assert spec.get('chapter_axioms')==[]
 assert spec.get('foundation_mode')=='actual_word_connections_47_55_only_no_legacy_claim_layer'
 for bad in ['identityComplete','ProfileDeterminesIdentity','CenterConstitutiveDistinguisher','fun x : Center => x = a','numerical_distinction_requires_center_constitutive_distinguisher']:
  assert bad not in source,bad
 for req in ['sense_as_sense_is_not_sufficient_for_warrant','sensory_material_and_success_are_not_sufficient_for_disclosive_status','center_distinction_supplies_same_domain_distinguisher','evidence_routes_are_exhaustive']:
  assert req in source,req
 conns=[c for s in spec['sections'] for c in s['connections']]
 assert [c['number'] for c in conns]==list(range(47,56))
 exact={
 47:('في مراتب المعرفة والوجود والعمل وحدود الانتقال','مجرد ثبوت حكم في رتبة الاستحقاق او التحقق او الفعل لا يكفي لنقله الى رتبة اخرى واذا وجد مورد يحفظ المواد السابقة ويرفع النتيجة لزم في النقل الصحيح مادة تستبعد ذلك المورد'),
 48:('في قصور الحس المجرد عن منح الحجية','الحس من حيث هو حس لا يكفي وحده لمنح حق قبول حكم'),
 49:('في قصور المعطى الحسي وحده عن الحكم الوجودي','لا يستخرج من المعطى الحسي بما هو معطى حكم وجودي على مصداق خارجي'),
 50:('في امكان الاستعمال العملي للحس من غير اثبات حجيته','يمكن استعمال الحس في تنظيم الفعل والتوقع من غير منحه حجية معرفية'),
 51:('في حد المواد الحسية والنجاح العملي في العلوم التجريبية','المادة الحسية والنجاح العملي لا يكفيان وحدهما لمنح النماذج التجريبية رتبة المعرفة الكاشفة وتبقى قابلية الاستعمال الاداتي مستقلة عن ذلك'),
 52:('في جهة التمايز لمراكز الحكم','الحكم الصادق بتمايز مركزين في جهة مركز الحكم يحتاج مميزا في عين تلك الجهة ولا يكفي الفرق الخارجي بلا جسر'),
 53:('في حصر طرق اثبات عقل اخر','طرق اثبات عقل اخر مستوفاة في الحضور المباشر والعقل المحض والحس والمركب منها'),
 54:('في قصور الحضور العقلي المباشر وحده عن اثبات عقل مغاير','الحضور العقلي المباشر لا يثبت مركز حكم مغايرا عن المركز الواحد'),
 55:('في قصور مفهوم العقل وحده عن اثبات مركز ثان','العقل المحض لا يستخرج من مفهوم العقل وحده وجود مركز ثان')}
 for c in conns:
  title,claim=exact[c['number']]
  assert c['title']==title and c['preserved_claims'][0]['title']==title and c['preserved_claims'][0]['text']==claim,(c['number'],c['title'],c['preserved_claims'][0])
  assert c['status']=='proved_from_prior_materials_and_local_analysis' and c['preserved_claims'][0]['status']=='proved'
  nums=[row['n'] for row in c['proof']]
  assert nums==list(range(1,len(nums)+1)) and len(nums)>=7,(c['number'],nums)
  starts={row['n'] for row in c['proof'] if row['text'].startswith('لنفرض')}
  assert starts=={x[0] for x in c['fitch_scopes']},(c['number'],starts,c['fitch_scopes'])
 with ZipFile(a.docx) as z:
  assert z.testzip() is None
  root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');kids=list(body)
  ci=next(i for i,x in enumerate(kids) if pid(x)==CHAPTER_PID);si=next(i for i,x in enumerate(kids) if pid(x)==SUBTITLE_PID);ei=next(i for i,x in enumerate(kids) if pid(x)==END_PID)
  assert ci<si<ei
  chapter_four_sections.verify(body,False)
  region=kids[si+1:ei];flat=[p for x in region for p in x.iter(W+'p') if txt(p)]
  all_text='\n'.join(txt(p) for p in flat)
  actual=[]
  for p in flat:
   m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
   if m:actual.append(int(m.group(1).translate(DIG)))
  assert actual==list(range(47,56)),actual
  assert 'إشارة في نفي مصدرية الدين للأخلاق' not in all_text
  for t in root.iter(W+'tbl'):
   q=t.find(W+'tblPr/'+W+'tblCaption')
   if q is not None:assert q.get(W+'val') not in {'EthicsSignalExhaustiveDivision','EthicsSignalDivisionConnector'},q.get(W+'val')
  for legacy in spec.get('forbidden_legacy_refs',[]):assert legacy not in all_text,('legacy',legacy)
  assert sum(1 for p in flat if txt(p)==spec['chapter_intro_title'])==1
  for q in spec['chapter_intro_paras']:assert sum(1 for p in flat if txt(p)==q)==1,('intro',q)
  for th in spec['chapter_theses']:
   refs=' و'.join('الوصل '+str(n).translate(AR) for n in th['connections'])
   rendered=f"أطروحة {str(th['n']).translate(AR)} {th['text']} ({refs})"
   assert sum(1 for p in flat if txt(p)==rendered)==1,('thesis',th['n'])
  proof_total=scope_total=0;records=[]
  for c in conns:
   heading='الوصل '+str(c['number']).translate(AR)
   i=next(i for i,p in enumerate(flat) if txt(p)==heading)
   j=next((k for k in range(i+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[k]))),len(flat))
   block=flat[i:j];bt=[txt(p) for p in block]
   assert bt.count(c['title'])==1,(c['number'],'title')
   proof_by={}
   for row in c['proof']:
    rendered=str(row['n']).translate(AR)+' '+row['text'];assert bt.count(rendered)==1,(c['number'],row['n']);proof_by[row['n']]=next(p for p in block if txt(p)==rendered)
   for x,z in c['fitch_scopes']:
    for k in range(x,z):assert table_caption(proof_by[k])==CAP,(c['number'],k)
    scope_total+=1
   proof_total+=len(c['proof']);records.append({'connection':c['number'],'status':c['status'],'proof_steps':len(c['proof']),'fitch_scopes':len(c['fitch_scopes'])})
 result={'status':'verified_exact_scope_ethics_connections','connections':list(range(47,56)),'connection_count':9,'proof_steps':proof_total,'standalone_signals':[],'fitch_scopes':scope_total,'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,'records':records,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
 a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
