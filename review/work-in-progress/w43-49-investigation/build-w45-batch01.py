from pathlib import Path
import json,hashlib,re
D=Path('w43-49-recovery');b=json.load(open(D/'w45-broad.json'));s=json.load(open(D/'w45-source.json'));r=json.load(open(D/'w45-reviewed.json'));h=lambda x:hashlib.sha256(x.encode()).hexdigest() if x is not None else None
# Read exact current shared definitions/premises from W44 candidate, retain author claims, and align
# immediately to exact numbered source roles. W44's held ontology is not independently certified.
w44={q['id']:q['new'] for i in (1,2) for q in json.load(open(D/f'w44-batch{i:02}.json'))['rows']}
w44.update({q['id']:q['new'] for q in json.load(open(D/'w44-v2-local-corrections.json'))['rows']})
def num(t): 
 m=re.match(r'^([مت])([0-9٠-٩]+)\*?\s',t);return (m[1],int(m[2])) if m else None
base={num(t):t for t in w44.values() if num(t)}
for n,t in list(base.items()):
 if n[0]=='ت' and n[1]>=15:
  # Do not duplicate an entire proof of definition; retain exact first sentence
  # of definition and point to actual prior host. Original reused definition
  # claims not made independent proof.
  t=t.split('برهان التعريف:')[0].strip().rstrip('.')
  if n[1] in (19,20): 
   continue
  base[n]=t.replace('*','',1)+f' (الوصل ٤٤، ت{n[1]}*).'
v={k:base[num(t)] for k,t in b.items() if num(t) in base}
assert len(v)==42,len(v)
v['25010D26']='في أن الزمان الحقيقي لا امتداد مقداريا ذاتيا له ولا يقاس بما يمس جهة قوامه (المطلوب أ)، وفي أن الزمان الحقيقي هو هو السيلان (المطلوب ب)، وفي تمييز نوعي الزمان (المطلوب ج).'
# Same reused W44 definitions, no duplicate local formal proof of prior definitions.
v['3147A112']='ت١٧ السيلان المأخوذ ماهويا هو السيلان من جهة فعليته وتحصله ونمطه وحد ظهوره (الوصل ٤٤، ت١٧*).'
v['4D72D430']='ت١٨ الاختلاف ثبوت تغاير بين طرفين في جهة أخذ محفوظة، إما بفرق في الحكم وإما بتباين عيني له منشأ صدق في جهة التحقق (الوصل ٤٤، ت١٨*).'
v['4943247C']='ت١٩ الاختلاف الماهوي الموردي اختلاف الحد التحديدي في مورد الظهور (الوصل ٤٤، ت١٩). وإمكان حفظ وحدة معنى الحد النوعي على موارد كثيرة ثابت في الوصل ٣٦، الخطوة ١٠٥.'
v['2FDB7241']='ت٢٠ الماهية النوعية الكلية حد ذهني صالح للصدق على كثيرين (الباب الأول، التعريف ٨). ويؤخذ في الحمل الشائع من جهة انطباقه على المتحقق بحسب القضية ١٧، الخطوة ١٢.'
v['6CA39504']='ت٢٣ لا تناهي الظهورات بالقوة وبالنوع عدم وقوف تعاقب أنواع الظهور على نوع أخير من جهة بقاء القابل، مع تناهي الظهور بالفعل في حد تعينه (الوصل ٤٤، ت٢٣*).'
v['5A98BB41']='ت٢٤ لا تناهي الماهيات الظهورية بالقوة والنوع عدم وقوف تعاقب حدود الظهورات المأخوذة من جهة تمايزها الماهوي النوعي على حد نوعي أخير (الوصل ٤٤، ت٢٤*).'
v['6E2703A2']='ت٢٥ لا تناهي السيلانات المأخوذة ماهويا بالقوة والنوع عدم وقوف تعاقب ما يؤخذ من جهات السيلان المتعينة بحدود ظهورها الماهوية عند عدد نوعي متناه (الوصل ٤٤، ت٢٥*).'
# Normalize local reference numerals without ranges/stack, exact W43/W44 role.
arab=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
for k,t in v.items():
 v[k]=re.sub(r'ت([0-9]+)\*',lambda m:'ت'+m[1].translate(arab)+'*',t)
rows=[{'id':k,'old':b[k],'new':t,'old_sha256':h(b[k]),'new_sha256':h(t),'source_sha256':h(s.get(k)),'reviewed_sha256':h(r.get(k)),'state':'candidate source role; held shared W20/25/31/34/35/44 not independently proven; title A restored from actual original /35 /50 /104'} for k,t in v.items()]
assert len(rows)==43
(D/'w45-batch01.json').write_text(json.dumps({'rows':rows,'note':'W45 inherited copied W44 definitions, still existing author content; corrected scope and shared citation roles. Actual original title lacked A; restored only missing A from author /35 and /50 /104; B/C source scope retained. Missing temporal definitions will be added with proof before section 1.'},ensure_ascii=False,indent=1));print(len(rows))
