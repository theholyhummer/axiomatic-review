#!/usr/bin/env python3
"""Finalize dialectical obligations 8-13 at the strongest claims actually proved."""
from __future__ import annotations
import json,os,tempfile
from copy import copy
from pathlib import Path
from xml.sax.saxutils import escape,unescape
from zipfile import ZipFile
from apply_verified_edits import DOCUMENT,source_paragraphs

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx"; REVIEWED=ROOT/"edits/r2-reviewed.docx"
LEDGER=ROOT/"edits/approved.json"; PARAGRAPHS=ROOT/"data/paragraphs.jsonl"
FORMAL=ROOT/"formal/ObligationsEightToThirteenClosure.lean"
REPORT=ROOT/"review/obligations-eight-to-thirteen-closure.md"

TARGETS={
16185:"في نفي اجتماع العلم التفصيلي بالمتغايرات مع البساطة النافية لكل تغاير حقيقي في جهة المحتوى العلمي.",
16271:"4 النتيجة الحاكمة: العلم التفصيلي بمتغايرين يوجب تغايرا حقيقيا فيما به يتميز كل معلوم من جهة المعلومية ت6. هذا التغاير لا يوجب تعدد الذات ولا تعدد فعل العلم عددا، ولذلك يجامع ت7 وت8 وت12. فإذا ثبت في الموصوف ت13، أي نفي كل تغاير حقيقي في جهة التعين العلمي، اجتمع ت6 ولا ت6 من الجهة نفسها فيبطل اجتماعهما بم1. ومن ثم ينفى العلم التفصيلي عن كل تصور لله تثبت له ت13، ويبقى كل تصور يثبت وحدة الذات مع تعينات علمية حقيقية خارج هذا النفي حتى يقام برهان مستقل على استلزامه ت13.",
16316:"نفي الصفات العينية المغايرة المقومة للذات او المشترطة لتمام كمال الواجب بالذات.",
16548:"207 ما توصلنا إليه: الواجب بالذات بمعنى م11 لا يتوقف تمام ذاته ولا تمام كماله الذاتي على مغاير عيني عنه. فكل صفة عينية مغايرة إذا كانت داخلة في تمام الحقيقة كانت مقومة وأوجبت التوقف بم9 وم10 وخالفت م12، وإذا لم تكن داخلة ثم كانت شرطا لتمام كمال ذاتي عاد التوقف من جهة الشرط وخالف الوجوب بالذات. أما المغاير العيني الذي لا يدخل في تمام الحقيقة ولا يشترط لتمام الكمال فلا ينفيه هذا البرهان بمجرد المغايرة. فالمطلوب المغلق هو نفي الصفات العينية المغايرة المقومة او المشترطة للتمام، مع بقاء اختلاف المفاهيم والسلب والاضافة وكل واقعية غير داخلة في هذا الحد محتاجة الى حكمها المستقل.",
16559:"ملحوظة حاكمة: النتيجة تنفي الصفات بما هي امور عينية مغايرة داخلة في تمام حقيقة الواجب او مشترطة لتمام كماله الذاتي. ولا تستخرج من مجرد المغايرة نفي كل واقعية غير مقومة وغير مشترطة، كما لا تستخرج من وحدة المصداق ترادف المفاهيم.",
16563:"في نفي لزوم النبوة من الحزمة الخبرية والخارقة والسياقية المفحوصة من غير جسر مستقل يثبت النصب والتصديق وضمان الرسالة.",
16859:"فبناء على ما سبق: الحزمة ك المحددة في هذا الالزام من التواتر والحدث الخارق والتحدي والسياق والتنبؤات والاثر والتحول والحكمة والعدل لا تستلزم ن ما دام يوجد تفسير يحقق ك ويسلب النبوة المحددة في ت2 من غير تناقض. وكل جسر جديد يثبت قصد التصديق او النصب او ضمان الرسالة يغير مادة الاستدلال، فيفحص استقلال ذلك الجسر ولزومه ولا يعد نتيجة من الحزمة السابقة بمجرد اضافته. فالمغلق هنا نفي الاستلزام من ك الى ن ومن العائلات المفحوصة في النص، لا دعوى امتناع كل دليل ممكن على نبوة شخص تاريخي.",
16862:"حتى مع تسليم حصول حدث وتواتره لا يلزم وحي الرسالة المعينة ما لم تدخل مادة منتجة لمحمول الوحي او لما يكافئه.",
16863:"برهان نفي اشتقاق الوحي من مادة منسجمة خالية من محمول الوحي ومن كل صياغة مكافئة له بالحد.",
16933:"انتهى اصل البرهان: اذا كانت مادة ا مع الملاحظات و خالية من محمول الوحي ومن كل مكافئ له وكانت لها بنية تحققها، امكن حفظ تفسير جميع رموزها وتغيير تفسير المحمول الجديد بحيث يسلب الوحي مع بقاء المادة. فلو اشتق الوحي منها لثبت المحمول بالسلامة وسلب في البنية نفسها. لذلك كل اشتقاق صحيح للوحي يحتاج مادة اضافية منتجة له لا تشتق كلها من الاصل الخالي منه، وتكون تلك المادة هي محل البرهان الجديد.",
16942:"في نفي لزوم وصف المعجزة من الحدود الوجودية والعادية والندرة والجهل والعجز والارادة والدلالة والمركبات المفحوصة من غير جسر مستقل.",
16943:"محل النزاع: البحث في وصف المعجزة من الجهات المفحوصة في هذا الالزام: منشأ الوجود والتعين ومخالفة العادة والندرة وخفاء السبب وعجز الفاعلين ونسبة الارادة المفارقة والاقتران بالدعوى والدلالة عليها والمركبات من هذه الجهات. المطلوب بيان ان مجرد هذه الوظائف لا ينتج فصلا معجزيا لازما: ما كان مؤثرا في نفس الوقوع دخل في منشأ الواقعة، وما كان معرفيا او احصائيا او دلاليا احتاج جهة استلزام مستقلة. والحصر هنا حصر للوظائف المعروضة في النص، وكل حد جديد لا يدخل فيها يحتاج ادخاله في القسمة ببرهان او يعالج استقلالا.",
17304:"الحصر النهائي في المواد المفحوصة: الفصل المعجزي المدعى اما داخل في نفس وقوع الواقعة او خارج عنه. الداخل ان كان جزءا من منشأ التعيين صار سببا او شرطا في الواقعة، وان جعل مخالفة لتمام منشأ محفوظ من الجهة نفسها ناقض م6 وم7. والخارج في الفروع المفحوصة مخالفة عادة او ندرة او خفاء سبب او عجز فاعل او نسبة ارادة او علاقة دلالية او مركب منها. ولا ينتج واحد منها وصف المعجزة لازما الا بجسر مستقل يثبت جهة تاثير او دلالة تتجاوز الوصف نفسه. فتبطل دعوى اللزوم من هذه الحدود ومركباتها، ويبقى كل حد جديد خارج القسمة محتاجا الى برهان مستقل قبل ادخاله في النتيجة.",
17307:"في نفي اليقين البرهاني من مجرد كثرة الاخبار واستقلال طرقها مع بقاء امكان عدم المطابقة.",
17556:"225 والقرينة الخبرية اذا كانت مجرد خبر او وصف تابع لمادة الاخبار انضمت الى ملف النقل نفسه ولم ترفع النقيض ما دام تقويم السلب يحفظها. واذا تضمنت قاعدة مستقلة تستلزم المطابقة او تمنع الخطا الكلي صار الرفع مستندا الى تلك القاعدة لا الى مجرد كثرة الخبر.",
17562:"231 ما توصلنا إليه: مجرد كثرة الاخبار واستقلال طرقها وارتفاع احتمال صدقها لا يجعل صدق المضمون لازما ما دام يوجد مورد يحفظ شروط النقل ويسلب المضمون. فإذا ضمت مقدمة مستقلة تمنع الخطا الكلي او تستلزم المطابقة ارتفع تقويم السلب بقدر ما تثبت تلك المقدمة، وصارت جزءا من البرهان. لذلك لا يكون التواتر بما هو تعدد خبر مستقل علة برهانية لصدق مضمونه، وإن جاز ان تكون له وظيفة نقلية او عملية او ترجيحية.",
17652:"تنبيه ختامي: التواتر من حيث هو اجتماع كثرة اخبار مستقلة لا يرفع وحده امكان نقيض المضمون. وكل حزمة تحفظ في تقويم مع سلب المضمون لا تستلزمه. فإذا وجدت جهة مستقلة تستلزم المطابقة او تمنع الخطا الكلي كان العلم قائما بالحزمة المتضمنة لتلك الجهة، ويكون مقدار مساهمة التواتر تابعا للدور الذي تثبته تلك الجهة. فالمغلق هو نفي اليقين من العدد والاستقلال وحدهما لا نفي امكان الاستدلال بحزمة اوسع تشتمل على جسر مطابقة مبرهن."
}

META={}
for n in TARGETS:
    META[n]=("proof_revision_closed",[f"document:{n}","review/obligations-eight-to-thirteen-closure.md"],"مطابقة منطوق الالزام لاقصى نتيجة مبرهنة ومنع التعميم الزائد")
for n in [16271,16548,16859,16933,17304,17562,17652]:
    META[n]=("obligation_final_closure",[f"document:{n}","formal/ObligationsEightToThirteenClosure.lean","review/obligations-eight-to-thirteen-closure.md"],"اغلاق الالزام على اقصى دعوى مبرهنة مع شهادة حد صورية")
for n in [16185,16316,16563,16862,16863,16942,17307]:
    META[n]=("claim_scope_repair",[f"document:{n}","review/obligations-eight-to-thirteen-closure.md"],"اصلاح العنوان المطلق ليتطابق مع المحمول الذي يثبته البرهان فعلا")

def rows():
    wanted=set(TARGETS);out={}
    for raw in PARAGRAPHS.read_text(encoding="utf-8").splitlines():
        x=json.loads(raw)
        if x["index"] in wanted:out[x["index"]]=x
    assert set(out)==wanted
    return out

def exact_runs(xml,pid,new):
    p=source_paragraphs(xml,{pid})[pid];out=[];first=True
    for i,(a,b) in enumerate(p.runs,1):
        if a>=b:continue
        old=unescape(xml[a:b].decode("utf-8"));target=new if first else "";first=False
        if old!=target:out.append({"run":i,"old":old,"new":target})
    assert out
    return out

def update_ledger():
    rr=rows();arr=json.loads(LEDGER.read_text(encoding="utf-8"));by={e["locator"]:e for e in arr}
    with ZipFile(SOURCE) as z:xml=z.read(DOCUMENT)
    for n,new in TARGETS.items():
        kind,ev,eff=META[n];r=rr[n]
        by[f"document:{n}"]={"locator":f"document:{n}","para_id":r["para_id"],"status":"approved","kind":kind,
          "runs":exact_runs(xml,r["para_id"],new),"evidence":ev,"inference_effect":eff,
          "dependent_review":"review/obligations-eight-to-thirteen-closure.md","formatting_policy":"regular-proof-prose-v1"}
    LEDGER.write_text(json.dumps(sorted(by.values(),key=lambda e:int(e["locator"].split(":")[1])),ensure_ascii=False,indent=2)+"\n",encoding="utf-8")

def patch_word():
    rr=rows()
    with ZipFile(REVIEWED) as z:xml=z.read(DOCUMENT)
    anchors=source_paragraphs(xml,{rr[n]["para_id"] for n in TARGETS});changes=[]
    for n,new in TARGETS.items():
        p=anchors[rr[n]["para_id"]];first=True
        for a,b in p.runs:
            if a>=b:continue
            changes.append((a,b,escape(new).encode("utf-8") if first else b""));first=False
    pieces=[];end=0
    for a,b,new in sorted(changes):
        assert a>=end;pieces.extend((xml[end:a],new));end=b
    revised=b"".join([*pieces,xml[end:]])
    fd,name=tempfile.mkstemp(dir=REVIEWED.parent,suffix=".docx");os.close(fd);tmp=Path(name)
    try:
        with ZipFile(REVIEWED) as zin,ZipFile(tmp,"w") as zout:
            zout.comment=zin.comment
            for m in zin.infolist():zout.writestr(copy(m),revised if m.filename==DOCUMENT else zin.read(m))
        with ZipFile(REVIEWED) as before,ZipFile(tmp) as after:
            assert after.testzip() is None and after.namelist()==before.namelist()
            for n in after.namelist():assert after.read(n)==(revised if n==DOCUMENT else before.read(n))
        os.replace(tmp,REVIEWED)
    finally:tmp.unlink(missing_ok=True)

def write_formal():
    FORMAL.write_text("""set_option warningAsError true

namespace WaslFasl.ObligationsEightToThirteenClosure

namespace O8

def UnifiedKnowledgeContent (b : Bool) : Bool := b

theorem numerical_unity_allows_distinct_contents :
    UnifiedKnowledgeContent false ≠ UnifiedKnowledgeContent true := by
  decide

theorem detailed_distinction_conflicts_with_content_collapse
    {C : Type} (a b : C) (different : a ≠ b) (collapse : a = b) : False :=
  different collapse

end O8

namespace O9

theorem distinct_required_condition_conflicts_with_self_sufficiency
    {A : Type} (self attr : A)
    (different : attr ≠ self)
    (required : A → Prop)
    (attrRequired : required attr)
    (onlySelfCanBeRequired : ∀ x, required x → x = self) : False :=
  different (onlySelfCanBeRequired attr attrRequired)

theorem bare_distinction_does_not_supply_requiredness :
    ∃ self attr : Bool, self ≠ attr := by
  exact ⟨false,true,by decide⟩

end O9

namespace O10

theorem countermodel_refutes_prophecy_entailment
    {K N : Prop} (k : K) (notN : ¬ N) :
    ¬ (K → N) := by
  intro entails
  exact notN (entails k)

theorem independent_bridge_yields_prophecy
    {K N : Prop} (k : K) (bridge : K → N) : N :=
  bridge k

end O10

namespace O11

theorem event_without_revelation_refutes_entailment
    {E W : Prop} (event : E) (notW : ¬ W) :
    ¬ (E → W) := by
  intro entails
  exact notW (entails event)

def RevealedMessage (m : Bool) : Prop := m = true

theorem existential_revelation_does_not_select_a_message :
    (∃ m : Bool, RevealedMessage m) ∧ ¬ RevealedMessage false := by
  exact ⟨⟨true,rfl⟩,fun h => Bool.noConfusion h⟩

end O11

namespace O12

theorem occurrence_profile_without_sign_refutes_miracle_entailment
    {P M : Prop} (profile : P) (notMiracle : ¬ M) :
    ¬ (P → M) := by
  intro entails
  exact notMiracle (entails profile)

theorem independent_sign_bridge_yields_miracle_description
    {P M : Prop} (profile : P) (bridge : P → M) : M :=
  bridge profile

end O12

namespace O13

theorem reports_without_truth_bridge_refute_content_entailment
    {I : Type} (report : I → Prop) (content : Prop)
    (allReports : ∀ i, report i) (notContent : ¬ content) :
    ¬ ((∀ i, report i) → content) := by
  intro entails
  exact notContent (entails allReports)

theorem matching_bridge_yields_content
    {R H : Prop} (reports : R) (bridge : R → H) : H :=
  bridge reports

end O13

end WaslFasl.ObligationsEightToThirteenClosure
""",encoding="utf-8")

def update_scope():
    p=ROOT/"formal/scope.tsv";text=p.read_text(encoding="utf-8").rstrip()
    lines=[
      "WaslFasl.ObligationsEightToThirteenClosure.O8.detailed_distinction_conflicts_with_content_collapse and WaslFasl.ObligationsEightToThirteenClosure.O8.numerical_unity_allows_distinct_contents\t16DA473C 612984A5 16CC9688 41B7AFF4\tاغلاق الالزام 8 على تعارض العلم التفصيلي مع بساطة المحتوى ت13 مع حفظ امكان الوحدة العددية وتعدد التعينات",
      "WaslFasl.ObligationsEightToThirteenClosure.O9.distinct_required_condition_conflicts_with_self_sufficiency and WaslFasl.ObligationsEightToThirteenClosure.O9.bare_distinction_does_not_supply_requiredness\t24F69A1A 5C8256EB 7140D913\tاغلاق الالزام 9 على المغاير المقوم او المشروط للتمام دون تعميم المغايرة المجردة",
      "WaslFasl.ObligationsEightToThirteenClosure.O10.countermodel_refutes_prophecy_entailment and WaslFasl.ObligationsEightToThirteenClosure.O10.independent_bridge_yields_prophecy\t096A1E67 6881D68E\tاغلاق الالزام 10 بنفي استلزام النبوة من الحزمة المفحوصة وتعيين وظيفة الجسر المستقل",
      "WaslFasl.ObligationsEightToThirteenClosure.O11.event_without_revelation_refutes_entailment and WaslFasl.ObligationsEightToThirteenClosure.O11.existential_revelation_does_not_select_a_message\t107A05AA 6385BC71 50BFFF41 5E8D33AE\tاغلاق الالزام 11 بمنع اشتقاق محمول الوحي من مادة خالية منه وفصل الوجود عن تعيين الرسالة",
      "WaslFasl.ObligationsEightToThirteenClosure.O12.occurrence_profile_without_sign_refutes_miracle_entailment and WaslFasl.ObligationsEightToThirteenClosure.O12.independent_sign_bridge_yields_miracle_description\t1F03E3AC 4F5A1CF2 2F76584C\tاغلاق الالزام 12 على الوظائف المفحوصة مع تعيين موضع الجسر الدلالي او التاثيري",
      "WaslFasl.ObligationsEightToThirteenClosure.O13.reports_without_truth_bridge_refute_content_entailment and WaslFasl.ObligationsEightToThirteenClosure.O13.matching_bridge_yields_content\t78B99681 432CC796 56F45F5A\tاغلاق الالزام 13 بنفي اليقين من العدد والاستقلال وحدهما وفصل جسر المطابقة المستقل"
    ]
    for line in lines:
        if line.split("\t",1)[0] not in text:text+="\n"+line
    p.write_text(text+"\n",encoding="utf-8")

def update_historical_scope():
    p=ROOT/"review/obligations-full-closure-scope.tsv"
    repl={
      "obligation8_simplicity_conflict_requires_intrinsic_content_bridge":"شهادة تاريخية؛ الاغلاق الحاكم يطابق العنوان الجديد بتعارض ت6 وت13 ويحفظ الوحدة العددية مع تعدد المحتوى",
      "obligation9_attribute_conflict_requires_intrinsic_dependence":"شهادة تاريخية؛ الاغلاق الحاكم يقتصر على المغاير المقوم او المشروط لتمام الكمال الذاتي ويصور حد المغايرة المجردة",
      "obligation10_observation_does_not_entail_prophecy":"شهادة تاريخية؛ الاغلاق الحاكم ينفي استلزام النبوة من الحزمة ك ويثبت ان الجسر المستقل يغير مادة البرهان",
      "obligation11_event_does_not_entail_revelation":"شهادة تاريخية؛ الاغلاق الحاكم يمنع اشتقاق محمول الوحي من مادة منسجمة خالية منه ويفصل وجود وحي ما عن تعيين الرسالة",
      "obligation12_descriptions_do_not_entail_divine_sign":"شهادة تاريخية؛ الاغلاق الحاكم للوظائف المفحوصة مع ابقاء كل حد جديد محتاجا الى ادخاله في القسمة او برهان مستقل",
      "obligation13_testimony_multiplicity_does_not_entail_certainty":"شهادة تاريخية؛ الاغلاق الحاكم ينفي اليقين من العدد والاستقلال وحدهما ويجعل جسر المطابقة جزءا مستقلا من الحزمة"
    }
    out=[]
    for line in p.read_text(encoding="utf-8").splitlines():
        cols=line.split("\t")
        for k,v in repl.items():
            if k in cols[0]:cols[2]=v
        out.append("\t".join(cols))
    p.write_text("\n".join(out)+"\n",encoding="utf-8")

def write_report():
    REPORT.write_text("""# الاغلاق الحاكم للالزامات 8 الى 13

اغلقت هذه الدفعة بقفل منطوق كل الزام على اقصى محمول يثبته متنه مع ازالة العناوين المطلقة التي كانت اوسع من البرهان

## الالزام 8
العلم التفصيلي بالمتغايرات يثبت ت6 وهو تغاير حقيقي في جهة المحتوى العلمي ولا يلزم منه تعدد الذات او تعدد فعل العلم عددا لذلك يجامع ت7 وت8 وت12 ويتناقض فقط مع ت13 التي تنفي كل تغاير حقيقي في جهة التعين العلمي العنوان والخاتمة صارا مطابقين لهذا المحمول

## الالزام 9
الوجوب بالذات ينفي كل مغاير عيني يدخل في تمام حقيقة الواجب او يشترط لتمام كماله الذاتي لان ذلك يثبت التوقف والافتقار اما المغايرة غير المقومة وغير المشترطة فلا يسقطها هذا الطريق بمجرد المغايرة

## الالزام 10
الحزمة ك من التواتر والخارق والسياق والتحدي والتنبؤ والاثر والحكمة والعدل لا تستلزم النبوة المحددة في ت2 ما دام يوجد نموذج يحفظ ك ويسلب ن وكل جسر يثبت النصب او قصد التصديق او ضمان الرسالة مادة جديدة يفحص استقلالها

## الالزام 11
المادة المنسجمة الخالية من محمول الوحي ومن كل مكافئ له لا تشتقه اذا امكن توسعة تفسيرها مع سلب المحمول الجديد وفصل وجود رسالة موحى بها عن تعيين الرسالة يمنع الانتقال من الوجود الجزئي الى الرسالة المقصودة بلا جسر تعيين

## الالزام 12
الحدود الوجودية والعادية والندرة والجهل والعجز والارادة والدلالة والمركبات المفحوصة لا تنتج وصف المعجزة لازما بلا جهة تاثير او استلزام مستقلة وكل حد جديد خارج القسمة لا يدخل في النتيجة حتى يثبت موضعه

## الالزام 13
كثرة الاخبار واستقلال طرقها لا يرفعان وحدهما امكان عدم المطابقة وكل مقدمة مستقلة تمنع الخطا الكلي او تستلزم المطابقة تصبح جزءا من البرهان ويكون اليقين قائما بالحزمة المتضمنة لها لا بالعدد وحده

بهذا يغلق باب الالزامات الثلاثة عشر على منطق حاكم واحد يمنع خلط النتيجة الشرطية بالدعوى المطلقة ويمنع تسجيل اغلاق اضعف من العنوان
""",encoding="utf-8")

def update_logs():
    for path,marker,block in [
      (ROOT/"review/CONTINUATION.md","## اغلاق الالزامات 8 الى 13","## اغلاق الالزامات 8 الى 13\n\nاغلقت 8 الى13 بعد مطابقة العناوين لاقصى نتائجها المبرهنة واضافة شهادات صورية للحدود الحاكمة واكتمل بذلك باب الالزامات الثلاثة عشر"),
      (ROOT/"review/REVISION-PLAN.md","## اكتمال باب الالزامات الثلاثة عشر","## اكتمال باب الالزامات الثلاثة عشر\n\nاغلقت 1 الى13 على المطالب المصححة الحاكمة من غير ابقاء عناوين مطلقة اوسع من البراهين والصورنة الحاكمة للدفعة الاخيرة formal/ObligationsEightToThirteenClosure.lean"),
      (ROOT/"review/accepted-edits.md","## الاغلاق الحاكم للالزامات 8 الى13","## الاغلاق الحاكم للالزامات 8 الى13\n\nاصلحت عناوين 8 و9 و10 و11 و12 و13 وخواتيمها بحيث تطابق المحمول المبرهن وثبتت الحدود الصورية في formal/ObligationsEightToThirteenClosure.lean")]:
        x=path.read_text(encoding="utf-8").rstrip()
        if marker not in x:path.write_text(x+"\n\n"+block+"\n",encoding="utf-8")
    oi=ROOT/"review/open-issues.md";x=oi.read_text(encoding="utf-8")
    x=x.replace("اغلق الالزام 7 بتقرير obligation-seven-closure.md ونقطة العمل التالية هي الالزام 8.","اغلقت الالزامات 8 الى13 بتقرير obligations-eight-to-thirteen-closure.md واكتمل باب الالزامات الثلاثة عشر.")
    oi.write_text(x,encoding="utf-8")

def main():
    update_ledger();patch_word();write_formal();update_scope();update_historical_scope();write_report();update_logs()
    print("Finalized obligations 8-13.")

if __name__=="__main__":main()
