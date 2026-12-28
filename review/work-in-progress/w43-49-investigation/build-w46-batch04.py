from pathlib import Path
import json,hashlib
D=Path(__file__).parent;b=json.load(open(D/'w46-broad.json'));r=[]
def E(k,t,slots=None):
 assert k in b and t!=b[k];a={'id':k,'before':b[k],'after':t,'reason':'verified Marx primary text/source-role and actual proof repair; W46-MARX-SOURCES.md','before_sha256':hashlib.sha256(b[k].encode()).hexdigest(),'after_sha256':hashlib.sha256(t.encode()).hexdigest()}
 if slots:a['note_slots']=slots
 r.append(a)
for row in json.load(open(D/'w46-marx-v2-noted-proposals.json'))['rows']:E(row[0],''.join(row[1:]),row[1:])
for k,t in json.load(open(D/'w46-marx-v2-body-proposals.json'))['rows'].items():
 if k=='7A4C0063':t='م١ يمتنع اجتماع الموجب والسالب في عين الحكم والمورد (المسلمة ١). فإذا صح تقرير الإثبات ثبت محموله في المورد، وإذا صح تقرير السلب انتفى المحمول من عين المورد. فتصحيحهما معا في تلك الجهة يلزم منه ما امتنع بالمسلمة الأولى.'
 E(k,t)
json.dump({'rows':r},open(D/'w46-batch04.json','w'),ensure_ascii=False,indent=1);print(len(r))
