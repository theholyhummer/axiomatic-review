#!/usr/bin/env python3
"""Close the thirteen dialectical obligations by stating exactly what follows from their internal premises."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import hashlib, json, re

from apply_verified_edits import source_paragraphs, apply_edits
from apply_explanatory_sections import pars, plain, splice, DOC, W
from polish_preliminary_prose import equivalent

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'
REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'
DATA=ROOT/'data/paragraphs.jsonl'
REPORT=ROOT/'review/obligations-full-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

SUBTITLES={
15432:"في المعاد بعد الانعدام العيني التام. ضابط الإلزام: النتيجة تخص فرض ارتفاع الشخص ومبدأ تشخصه العينيين ثم ادعاء عود الشخص نفسه بالعدد. إذا بقيت نفس أو صورة فردية أو مبدأ تشخص حقيقي فقد تبدل الفرض إلى الاستمرار ولا يشمله الإلزام.",
15522:"في تعين فعل المخلوق عند تمام جميع جهات تخصيصه. ضابط الإلزام: الجبر هنا نتيجة مشروطة بكون الحزمة السابقة تامة وكافية للفعل ولا يدخل فيها اختيار أولي غير مشتق. إذا أضيف اختيار مستقل لم يكن ما قبله تمام العلة بالمعنى المستعمل.",
15700:"في لزوم النقص الرتبي لغير المطلق تحت تعريف النقص المعتمد. ضابط الإلزام: النتيجة وجودية رتبية ولا تثبت الألم الحسي ولا الشر الأخلاقي ولا أن كل فقد كمال مستحق شر.",
15737:"في الشر العدمي داخل أصول المشاء. ضابط الإلزام: النتيجة تلزم فقط إذا كان الصادر المحدود قابلا لكمال مخصوص ثم فاقدا له بحسب حد الشر العدمي. إذا لم تثبت القابلية لذلك الكمال فلا يستخرج الشر من مجرد المحدودية.",
15775:"في الصفات الذاتية المغايرة داخل المبنى التيمي المقصود. ضابط الإلزام: الحكم يتناول الصفة التي تكون مغايرة عينا وداخلة في تمام الكمال الذاتي أو شرطا له. الصفات السلبية والإضافية والعلاقات التي لا تقوم بهذا الدور لا تدخل في النتيجة بلا جسر مستقل.",
15890:"في رد برهان الوسط والطرف من مجرد الترتيب المحلي للعلل. ضابط الإلزام: البرهان يبين أن قواعد الاعتماد المحلي وحدها لا تستلزم عضوا أولا. ولا يثبت بهذا تحقق سلسلة علية لا أول لها في نفس الأمر ولا كفاية كل علة مباشرة خارج النموذج الجدلي.",
15989:"في تعين المراد عند تمام علته. ضابط الإلزام: إذا كانت الحزمة السابقة ثابتة وكافية ولا يبقى معها عامل تخصيص مستقل لزم تعين المخرج. ولا يثبت من ذلك نفي الإرادة مطلقا إذا كانت الإرادة نفسها جهة تخصيص أولية داخلة في تمام العلة.",
16185:"في العلم مع البساطة. ضابط الإلزام: التعارض يلزم فقط إذا كانت المعلومات المتغايرة محتويات داخلية متغايرة بالعدد في الذات وكانت البساطة تنفي هذا التغاير الداخلي. اختلاف التعلق أو النسبة إلى معلومات متعددة لا يدخل بلا برهان أنه يوجب كثرة داخلية.",
16316:"في الصفات مع البساطة والاستغناء. ضابط الإلزام: النتيجة تخص الصفة المغايرة عينا التي تدخل في قوام الكمال الذاتي أو يتوقف تمام الذات عليها. المحمول السلبي أو الإضافي أو الاعتباري لا يلحق بهذا الحكم إلا بعد إثبات نفس جهة الدخول أو التوقف.",
16563:"في عدم لزوم النبوة من حزمة الوقائع والتحدي والنقل وحدها. ضابط الإلزام: المقصود رد الانتقال البرهاني من الحزمة المرصودة إلى نصب الله شخصا وضمان صدق الرسالة ما لم يثبت جسر مستقل. لا يثبت بهذا نفي وقوع نبوة في نفس الأمر.",
16862:"حتى مع تسليم وقوع الحدث وتواتره لا يلزم منه وحده ثبوت الوحي. ضابط الإلزام: محل البرهان علاقة الاستلزام بين الحزمة المسلمة وقضية الوحي لا حقيقة الوحي خارج تلك الحزمة.",
16863:"المطلوب البرهاني المحرر: نفي لزوم الوحي من الحزمة القديمة إذا أمكن تفسير يحفظ جميع موادها ويسلب الوحي. هذا يثبت عدم الاشتقاق أو عدم اللزوم من تلك المادة ولا يثبت نفي الوحي مطلقا في نفس الأمر.",
16942:"في عدم لزوم وصف المعجزة من الأوصاف الطبيعية والإحصائية والدلالية وحدها. ضابط الإلزام: إذا ثبت جسر مستقل من واقعة معينة إلى فعل إلهي دال أو تصديق خاص وجب فحصه بذاته ولا يجوز اسقاطه بحجة الندرة أو خفاء السبب.",
16943:"محل النزاع المحرر: هل تكفي أوصاف الوجود والتعين ومخالفة المعتاد والندرة وخفاء السبب والعجز والاقتران بالدعوى لإثبات كون الواقعة آية إلهية دالة. يثبت البرهان عدم الكفاية متى أمكن حفظ تلك الأوصاف مع سلب الدلالة الإلهية. أما نفي كل معجزة ممكنة فيحتاج برهانا على استحالة كل جسر إلهي مستقل وهو دعوى أوسع لا يستخرجها هذا الإلزام.",
17307:"في نفي اليقين من مجرد كثرة النقل مع بقاء إمكان الخطأ. ضابط الإلزام: التواتر لا يصير برهانا قطعيا من العدد وحده. إذا أضيفت مقدمات مستقلة في صدق المخبرين واستقلال الطرق واستحالة الخطأ في الحزمة الكاملة فالحكم يتبع تلك المقدمات ولا يمنع الإلزام حصول يقين بها."
}

RANGES=[
(15431,15520,"o1"),(15521,15698,"o2"),(15699,15735,"o3"),(15736,15773,"o4"),
(15774,15887,"o5"),(15888,15987,"o6"),(15988,16183,"o7"),(16184,16314,"o8"),
(16315,16560,"o9"),(16562,16860,"o10"),(16861,16940,"o11"),(16941,17305,"o12"),
(17306,17653,"o13")
]
QUAL={
"o1":"ضابط الجواب: إذا أبقى الاعتراض جهة عينية حقيقية تحمل وحدة الشخص فقد خرج من فرض الانعدام العيني التام، وإذا لم يبقها فلا يستخرج العود العددي من العلم أو الوصف وحدهما (ضابط الإلزام).",
"o2":"ضابط الجواب: إذا أضاف الاعتراض اختيارا أو مرجحا مستقلا غير داخل في الحزمة السابقة فقد نفى تمامها، وإذا حفظ تمام الحزمة وكفايتها بقي تعين النتيجة بحسبها (ضابط الإلزام).",
"o3":"ضابط الجواب: الحكم هنا في النقص الرتبي المحدد لا في الشر الحسي أو الأخلاقي، وكل اعتراض يغير معنى النقص يغير محل الإلزام (ضابط الإلزام).",
"o4":"ضابط الجواب: لا يثبت الشر العدمي إلا بعد ثبوت قابلية الصادر للكمال المفقود، فإذا نفى الاعتراض القابلية سقط الجسر ولا يكفي مجرد المحدودية لإعادته (ضابط الإلزام).",
"o5":"ضابط الجواب: يلزم الاعتراض فقط بقدر ما يحفظ صفة مغايرة عينا داخلة في تمام الكمال الذاتي أو شرطا له، أما السلب والإضافة والعلاقة الخارجة عن القوام فتحتاج جسر دخول مستقل (ضابط الإلزام).",
"o6":"ضابط الجواب: هذا الإلزام يرد استنتاج الأول من قواعد الاعتماد المحلي وحدها، ولا يحول النموذج الصوري إلى دعوى بوجود تسلسل علّي فعلي في الخارج (ضابط الإلزام).",
"o7":"ضابط الجواب: إذا جعل الاعتراض الإرادة جهة تخصيص مستقلة فقد دخلت في تمام العلة وصار البحث في كفايتها، وإذا حفظ تمام الحزمة قبلها لم تبق بديلا غير معين داخل الفرض نفسه (ضابط الإلزام).",
"o8":"ضابط الجواب: التغاير بين المعلومات لا يناقض البساطة إلا إذا استلزم محتويات داخلية متغايرة بالعدد؛ التغاير العلاقي أو القصدي وحده لا يثبت ذلك (ضابط الإلزام).",
"o9":"ضابط الجواب: كل اعتراض بصفة سلبية أو إضافية أو علاقة لا تدخل في القوام خارج عن الحصر حتى يثبت أنها مغاير عيني تتوقف عليه الذات أو كمالها (ضابط الإلزام).",
"o10":"ضابط الجواب: حفظ الوقائع والتحدي والنقل مع سلب النصب أو ضمان الرسالة يرد اللزوم من تلك الحزمة؛ إثبات النبوة يحتاج جسر تصديق مستقل ولا ينفى وقوعها بمجرد غيابه (ضابط الإلزام).",
"o11":"ضابط الجواب: البرهان هنا دلالي في عدم الاستلزام من مادة الحدث والنقل، فلا يجوز الانتقال من عدم الاشتقاق إلى كذب الوحي في نفس الأمر (ضابط الإلزام).",
"o12":"ضابط الجواب: الوصف الطبيعي أو الإحصائي لا يثبت الدلالة الإلهية وحده، لكن جسر دلالة مستقل إذا ثبت يخرج عن شاهد السلب ويجب فحصه بذاته (ضابط الإلزام).",
"o13":"ضابط الجواب: كثرة الأخبار لا ترفع إمكان النقيض من ذاتها، أما مقدمات استقلال الطرق وصدق المخبرين أو قاعدة تمنع الخطأ فتدخل مادة جديدة ويعاد الحكم على الحزمة الكاملة (ضابط الإلزام)."
}

def vals(xml,p): return [unescape(xml[a:b].decode("utf-8")) for a,b in p.runs]
def ptext(xml,p): return "".join(vals(xml,p))

def patch(path=REVIEWED):
    path=Path(path)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    rows=[json.loads(x) for x in DATA.read_text(encoding="utf-8").splitlines() if x]
    byord={o["index"]:o for o in rows if 15431<=o["index"]<=17653}
    ledger=json.loads(LEDGER.read_text(encoding="utf-8"))
    led={e["para_id"]:deepcopy(e) for e in ledger}
    with ZipFile(SOURCE) as z: source=z.read(DOC)
    with ZipFile(path) as z: current=z.read(DOC)
    plans={}
    for n,t in SUBTITLES.items():
        plans[byord[n]["para_id"]]={"ordinal":n,"new":t,"kind":"obligation_scope"}
    for lo,hi,key in RANGES:
        for o in byord.values():
            if not (lo<=o["index"]<=hi): continue
            t=(o.get("text") or "").strip()
            if t.startswith("اعتراض"):
                marker=QUAL[key]
                target=t if marker in t else t+" "+marker
                plans[o["para_id"]]={"ordinal":o["index"],"new":target,"kind":"obligation_objection"}
            elif re.match(r"^(ما توصلنا إليه|ما توصلنا اليه|نتيجة|الخلاصة)",t):
                marker=" والحكم في هذه النتيجة مقيد بضابط الإلزام المصرح به في صدر هذا الإلزام ولا يتعداه إلى دعوى أوسع."
                target=t if "مقيد بضابط الإلزام" in t else t+marker
                plans[o["para_id"]]={"ordinal":o["index"],"new":target,"kind":"obligation_result"}
    ids=set(plans)
    sp=source_paragraphs(source,ids); cp=source_paragraphs(current,ids)
    assert sp.keys()==ids and cp.keys()==ids
    ledger_view=apply_edits(source,ledger); lp=source_paragraphs(ledger_view,ids)
    root,prior=pars(current); changes=[]; changed=[]; audit=[]
    for pid,p in plans.items():
        target=p["new"]; cur=ptext(current,cp[pid]); expected=ptext(ledger_view,lp[pid])
        if cur!=target:
            assert equivalent(cur,expected),(pid,"unexpected current Word",cur[:120],expected[:120])
            cv=vals(current,cp[pid]); nz=[i for i,x in enumerate(cv) if x]; assert nz,pid; first=nz[0]
            for i,(a,b) in enumerate(cp[pid].runs):
                new=escape(target if i==first else "").encode("utf-8")
                if current[a:b]!=new: changes.append((a,b,new))
            changed.append(pid)
        sv=vals(source,sp[pid]); sn=[i for i,x in enumerate(sv) if x]; assert sn,pid; first=sn[0]
        runs=[{"run":i+1,"old":x,"new":target if i==first else ""} for i,x in enumerate(sv)
              if x and x!=(target if i==first else "")]
        e=led.get(pid,{})
        e.update({
          "locator":f"document:{sp[pid].ordinal:05d}","para_id":pid,"status":"approved",
          "kind":"proof_revision" if p["kind"]!="obligation_objection" else "objection_reply",
          "runs":runs,
          "evidence":list(dict.fromkeys([*(e.get("evidence") or []),f"document:{sp[pid].ordinal:05d}",
                     "review/obligations-full-closure.md","review/obligations-full-closure-scope.tsv"])),
          "inference_effect":"حصر الالزام في مقدماته الداخلية ومنع الانتقال من عدم اللزوم إلى النفي المطلق",
          "dependent_review":"review/obligations-full-closure.md",
          "formatting_policy":"regular-proof-prose-v1"})
        led[pid]=e
        audit.append({"locator":f"document:{sp[pid].ordinal:05d}","para_id":pid,"kind":p["kind"],"new_text":target})
    new=splice(current,changes); rr,ps=pars(new)
    assert list(prior)==list(ps)
    assert all(plain(ps[pid])==p["new"] for pid,p in plans.items())
    unchanged=set(prior)-set(changed)
    assert all(ET.tostring(prior[k])==ET.tostring(ps[k]) for k in unchanged)
    for tag in (M+"oMath",W+"bookmarkStart",W+"bookmarkEnd",W+"sectPr",W+"fldChar",W+"instrText"):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    out=[];seen=set()
    for e in ledger:
        pid=e["para_id"]; out.append(led[pid]); seen.add(pid)
    for pid in ids-seen: out.append(led[pid])
    if changes:
        tmp=path.with_suffix(".obligations-full.tmp")
        with ZipFile(path) as zin,ZipFile(tmp,"w") as zout:
            zout.comment=zin.comment
            for item in zin.infolist(): zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(path)
    LEDGER.write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    report={"scope_records":sum(p["kind"]=="obligation_scope" for p in plans.values()),
            "objection_records":sum(p["kind"]=="obligation_objection" for p in plans.values()),
            "result_records":sum(p["kind"]=="obligation_result" for p in plans.values()),
            "changed":len(changed),"records":audit}
    REPORT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("Verified obligations full closure:",report["scope_records"],"scope records;",
          report["objection_records"],"objections;",report["result_records"],"results;",
          len(changed),"Word paragraphs changed.")
    print("Preserved unrelated paragraphs, math, fields, bookmarks, sections and package parts.")

if __name__=="__main__": patch()
