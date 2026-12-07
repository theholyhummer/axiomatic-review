#!/usr/bin/env python3
"""Reassess obligations 1-5 at their original claim strength."""
from __future__ import annotations
import json
import os
import tempfile
from copy import copy
from pathlib import Path
from xml.sax.saxutils import escape, unescape
from zipfile import ZipFile
from apply_verified_edits import DOCUMENT, source_paragraphs

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx"
LEDGER=ROOT/"edits/approved.json"
REVIEWED=ROOT/"edits/r2-reviewed.docx"
PARAGRAPHS=ROOT/"data/paragraphs.jsonl"
REPORT=ROOT/"review/obligations-first-five-reassessment.md"
FORMAL=ROOT/"formal/ObligationsFirstFiveReassessment.lean"

TARGETS={
15463:"ق14 المطلوب: الإعادة العددية بعد الانعدام التام ممتنعة. يثبت ق1 أن الهوية العددية تحتاج إلى جهة وحدة عينية، ويثبت ت1 وق11 ارتفاع كل جهة قائمة بس في ر2، ويثبت ق2 وق3 عدم كفاية التعين العلمي. ويبقى لإتمام المطلوب استبعاد جهة هوية طرفية مباشرة بين ر1 ور3 لا تتحقق بوصفها حاملا قائما في ر2؛ وخلو الرتبة الوسطى وحده لا ينفي هذه الصورة. (موضع التحقيق: ت5 وق1 وق13).",
15497:"10 المطلوب النهائي: المعاد القائم على بقاء نفس أو صورة فردية ممكن من جهة الهوية لأنه استمرار، والمعاد القائم على انعدام الذات ومبدأ تشخصها ثم خلق مطابق لاحق ينتج مثلا لا عين الشخص. ثبتت عدم كفاية التطابق والعلم والقصد والذاكرة والجزاء؛ ويبقى إتمام الشق الثاني متوقفا على البرهان الداخلي لق14 في صورة الهوية الطرفية غير المتصلة. (موضع التحقيق، ق14).",
15534:"م11 منع التسلسل في تمام جهة الفعل المتحقق: المطلوب أن كل فعل متحقق بالفعل يمتنع أن يستند في تمام جهة تحققه إلى نزول غير منته لا يحصل معه أصل قوامي حاسم. يثبت م6 وم7 أن تمام الموجب المحلي يوجب معلوله، ولا يثبت منهما وحدهما حسن تأسيس جميع جهات التوقف؛ فقد تتم كل حلقة بموجب سابق مع بقاء ترتيب غير حسن التأسيس. لذلك لا يستعمل م11 في الحصر العام إلا بعد إثبات أن كل نزول غير منته في الموجبات المحلية يمنع تمام جهة الفعل نفسه. (موضع التحقيق: استيعاب منع التسلسل لكل سلسلة من موجبات محلية تامة).",
15629:"19 المطلوب النهائي: المذهب التيمي إما يجعل مجموع الخلق والمشيئة والعلم والحكمة وقدرة العبد وداعيه وإرادته كافيا للفعل فيثبت الوجوب بالغير مع الاختيار النفسي، أو يجعله غير كاف فيحتاج إلى متمم، أو يجعل العبد مستقلا فيرجع إلى التفويض، أو يبقي الفرق بلا جهة وهذا يخالف م5. ثبت الحصر في كل فرع ثبت فيه تمام جهة الفعل أو ظهر المخصص المغاير، ويبقى تعميمه على جميع سلاسل التخصيص متوقفا على م11 بالمعنى القوي الذي يستبعد سلسلة غير حسنة التأسيس من موجبات محلية تامة. (موضع التحقيق، م11).",
15705:"ت5 فرض المحل الجدلي في ب: الله هو المطلق الواحد في جهة الإطلاق محل البحث. لا يستخرج هذا التفرد من م1 وت4 وحدهما؛ لأن مجرد التغاير العددي لا يساوي الحد أو فقد الكمال. لذلك يستعمل ت5 هنا بوصفه قيدا مصرحا في ب، وهو نفسه المقرر لاحقا في ت14، لا بوصفه نتيجة من عدم التناقض.",
15726:"ق25 النتيجة. إذا ثبت في ب مطلق واحد وثبت موجود مغاير له لزم أن المغاير غير مطلق في الجهة نفسها، وهذا هو النقص الرتبي المحدد في ت8. وبما أن ب يستلزم م، فكل جواب داخلي يلزم عن ب ثم يدعي حسم م بنفيها يجعل ب مستلزما م ولا م معا. وكل زيادة حاسمة تنفي م مع إبقاء ب تناقض لازما من لوازم ب؛ فإن رفعت قيدا من ب فقد غيرت محل المسألة. فينتج أن النقص الرتبي لازم من ب، وأن حسمه بنفيه مع حفظ ب ممتنع. (بالاستناد إلى ت8 وت14 وق17–ق24).",
15770:"القسم الثلاثون: المعضلة المختصة بالمشاء. ثبت في الأقسام السابقة أن ب يستلزم م: المرتبة المحدودة المجعولة عن الواجب يلزم حدها قصورا عدميا بالعرض. فلو كان ت جوابا داخليا من ب وحاسما بمعنى أن ب مع ت يستلزم لا م، لزم من ب نفسه ت ثم لا م، مع أن ب يستلزم م، فيجتمع م ولا م. فكل جواب داخلي يحفظ ب يمتنع أن يحسم م بنفيها.",
15771:"القسم الحادي والثلاثون: حصر المخارج بالنسبة إلى م المحررة. الجواب إما يحفظ ب أو يغير ب. إن حفظ ب بقيت م لازمة فلا يكون نفيها حاسما متسقا. وإن غير أصلا من ب خرج عن الحسم الداخلي المحدد في محل النزاع. وأما قبول م مع بيان حكمة أو غاية فلا ينفي م أصلا، فلا يدخل في الحسم بمعنى رفعها. بهذا الحصر لا يحتاج الإلزام إلى دعوى دور أو تسلسل في نفس الجواب.",
15772:"القسم الثاني والثلاثون: ما توصلنا إليه أن الفاعل أوجد وجودا محدودا معينا يلزمه عدم مخصوص. وهذا كاف لإثبات م داخل ب، لأن القابل الذي نسب إليه النقص ليس مستقلا عن الفاعل، والحد الذي أنتج القصور لازم للمرتبة، والمرتبة معينة من الفاعل. ومن ثم لا يوجد جواب داخلي يحفظ ب ثم ينفي م من الجهة نفسها؛ فإن قبل م وفسر حكمتها فقد أبقاها، وإن نفى أصلا من ب فقد غير محل الإلزام. (بالاستناد إلى الأقسام الثالث والرابع والسادس عشر والثلاثين والحادي والثلاثين).",
15842:"37 افرض صحة الحزمة المحددة في المطلوب: ذات واجبة، وصفات حقيقية متغايرة قائمة بها لا بنفسها، مع نفي كل عدم استقلال قوامي. من ت3 يثبت أن الصفة قائمة بالذات لا بنفسها، ومن د6 هذا هو عدم الاستقلال في جهة القيام. وفرض الحزمة ينفي كل عدم استقلال قوامي، فيثبت للصفة نفسها عدم الاستقلال وينفى عنها من الجهة نفسها، وهذا يخالف م2 مباشرة. فتبطل الحزمة. أما مسالك جهة الصدق والكثرة والتلازم فهي شواهد زائدة ولا يحتاج إليها هذا الخلف.",
15843:"38 إذن الله الخاص بالتيمية ممتنع مطلقا بالمعنى المحدد هنا: استحالة الجمع بين صفات حقيقية متغايرة قائمة بالذات لا بنفسها وبين نفي الكثرة القوامية وعدم الاستقلال القوامي ودعوى واجب قائم بنفسه من جهة تمام مسماه، من غير اعتماد على أجزاء ولا جنس ولا فصل ولا كليات خارجية ولا قياس عرض بجسم. ويكفي في إبطال هذه الحزمة التناقض المباشر بين ت3 ود6 ونفي عدم الاستقلال القوامي في الخطوة 37."
}
META={
15463:("claim_restoration_open",["document:15437","document:15440","document:15441","document:15462","formal/BookProofs.lean#WaslFasl.NumericalRestoration.direct_relation_with_empty_middle","review/numerical-restoration-repair.md","review/obligations-first-five-reassessment.md"],"حفظ مطلوب امتناع الإعادة العددية وتعيين الجسر الطرفي غير المتصل بوصفه موضع التحقيق بدل تسجيل نتيجة أخص مغلقة"),
15497:("claim_restoration_open",["document:15463","formal/BookProofs.lean#WaslFasl.NumericalRestoration.direct_relation_with_empty_middle","review/obligations-first-five-reassessment.md"],"استعادة الخاتمة الأصلية بوصفها المطلوب العام مع بيان الموضع البرهاني الباقي دون تضييق الدعوى"),
15534:("proof_revision_open",["document:15529","document:15530","formal/BookProofs.lean#WaslFasl.CompletedRegressIndependence.counterexample_to_wellfoundedness_from_completed_totality","review/completed-regress-independence.md","review/obligations-first-five-reassessment.md"],"فصل تمام كل موجب محلي عن حسن تأسيس سلسلة الموجبات وتعيين موضع البرهان اللازم لم11"),
15629:("claim_restoration_open",["document:15534","formal/BookProofs.lean#WaslFasl.CompletedRegressIndependence.counterexample_to_wellfoundedness_from_completed_totality","review/obligations-first-five-reassessment.md"],"استعادة دعوى الجبر الأصلية مع إبقاء تعميم م11 مفتوحا بدل اعتماد الإغلاق الشرطي الأخص"),
15705:("premise_classification",["document:15714","review/obligations-first-five-reassessment.md"],"منع استخراج وحدانية المطلق من عدم التناقض وحده وتصنيفها ضمن حزمة ب الجدلية المصرح بها"),
15726:("proof_revision_closed",["document:15708","document:15714","document:15718","document:15719","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation3_rank_deficit_from_unique_absolute","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation3_internal_denial_is_inconsistent","review/obligations-first-five-reassessment.md"],"إغلاق النقص الرتبي التقني على حزمة ب نفسها مع حفظ معنى م وعدم نقله إلى شر أخلاقي أو حسي"),
15770:("proof_revision_closed",["document:15739","document:15756","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation4_internal_denial_is_inconsistent","review/obligations-first-five-reassessment.md"],"استبدال مسلك الدور والتسلسل بحجة مباشرة من ب إلى م ومن داخلية الجواب إلى امتناع نفي م"),
15771:("proof_revision_closed",["document:15739","document:15770","review/obligations-first-five-reassessment.md"],"حصر مخارج الجواب بحسب حفظ ب أو تغييرها مع فصل تفسير الحكمة عن نفي م"),
15772:("proof_revision_closed",["document:15743","document:15755","document:15756","document:15770","document:15771","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation4_internal_denial_is_inconsistent","review/obligations-first-five-reassessment.md"],"استعادة خاتمة الإلزام المشائي على م التقنية وإغلاق الحسم الداخلي النافي من غير جسر أخلاقي زائد"),
15842:("proof_revision_closed",["document:15787","document:15800","document:15843","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation5_attribute_nonselfstanding_conflicts_with_denial","review/obligations-first-five-reassessment.md"],"رد الحزمة المحددة بتناقض مباشر بين قيام الصفة لا بنفسها ونفي كل عدم استقلال قوامي دون نقل قيام الصفة إلى افتقار الذات"),
15843:("proof_revision_closed",["document:15787","document:15800","document:15842","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation5_attribute_nonselfstanding_conflicts_with_denial","review/obligations-first-five-reassessment.md"],"استعادة الخاتمة الأصلية للحزمة المحددة وإغلاقها من مواد الإلزام الداخلية")
}

def rows():
    wanted=set(TARGETS); out={}
    for raw in PARAGRAPHS.read_text(encoding="utf-8").splitlines():
        x=json.loads(raw)
        if x["index"] in wanted: out[x["index"]]=x
    assert set(out)==wanted
    return out

def exact_runs(xml,para_id,replacement):
    p=source_paragraphs(xml,{para_id})[para_id]; result=[]; wrote=False
    for i,(start,stop) in enumerate(p.runs,1):
        if start>=stop: continue
        old=unescape(xml[start:stop].decode("utf-8"))
        new=replacement if not wrote else ""
        wrote=True
        if old!=new: result.append({"run":i,"old":old,"new":new})
    assert wrote and result
    return result

def update_ledger():
    rr=rows(); edits=json.loads(LEDGER.read_text(encoding="utf-8")); by={e["locator"]:e for e in edits}
    with ZipFile(SOURCE) as z: xml=z.read(DOCUMENT)
    for n,replacement in TARGETS.items():
        kind,evidence,effect=META[n]; row=rr[n]
        by[f"document:{n}"]={"locator":f"document:{n}","para_id":row["para_id"],"status":"approved","kind":kind,
          "runs":exact_runs(xml,row["para_id"],replacement),"evidence":evidence,"inference_effect":effect,
          "dependent_review":"review/obligations-first-five-reassessment.md","formatting_policy":"regular-proof-prose-v1"}
    ordered=sorted(by.values(),key=lambda e:int(e["locator"].split(":")[1]))
    LEDGER.write_text(json.dumps(ordered,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")

def patch_reviewed_word():
    rr=rows()
    with ZipFile(REVIEWED) as current:
        xml=current.read(DOCUMENT)
    ids={rr[n]["para_id"] for n in TARGETS}
    anchors=source_paragraphs(xml,ids)
    assert set(anchors)==ids
    changes=[]
    for n,replacement in TARGETS.items():
        p=anchors[rr[n]["para_id"]]
        wrote=False
        for start,stop in p.runs:
            if start>=stop: continue
            new=escape(replacement).encode("utf-8") if not wrote else b""
            wrote=True
            changes.append((start,stop,new))
        assert wrote
    pieces=[]; end=0
    for start,stop,new in sorted(changes):
        assert start>=end
        pieces.extend((xml[end:start],new)); end=stop
    revised=b"".join([*pieces,xml[end:]])
    fd,tmpname=tempfile.mkstemp(dir=REVIEWED.parent,suffix=".docx")
    os.close(fd); tmp=Path(tmpname)
    try:
        with ZipFile(REVIEWED) as current, ZipFile(tmp,"w") as out:
            out.comment=current.comment
            for member in current.infolist():
                data=revised if member.filename==DOCUMENT else current.read(member)
                out.writestr(copy(member),data)
        with ZipFile(REVIEWED) as before, ZipFile(tmp) as after:
            assert after.testzip() is None
            assert after.namelist()==before.namelist()
            for name in after.namelist():
                expected=revised if name==DOCUMENT else before.read(name)
                assert after.read(name)==expected
        os.replace(tmp,REVIEWED)
    finally:
        tmp.unlink(missing_ok=True)

def write_formal():
    FORMAL.write_text("""import BookProofs

set_option warningAsError true

namespace WaslFasl.ObligationsFirstFiveReassessment

theorem obligation1_middle_gap_allows_direct_endpoint_relation :
    ∃ (present : Nat → Prop) (rel : Nat → Nat → Prop),
      present 0 ∧ ¬ present 1 ∧ present 2 ∧ rel 0 2 ∧
      (∀ x y, rel x y → present x ∧ present y) :=
  WaslFasl.NumericalRestoration.direct_relation_with_empty_middle

theorem obligation2_completed_totality_can_be_nonwellfounded :
    (∀ w t x, WaslFasl.CompletedRegressIndependence.occurs w t x →
      WaslFasl.CompletedRegressIndependence.completeAt w t x) ∧
    ¬ WellFounded WaslFasl.CompletedRegressIndependence.precedes := by
  exact ⟨WaslFasl.CompletedRegressIndependence.every_actual_fact_has_completed_totality,
    WaslFasl.CompletedRegressIndependence.order_not_wellfounded⟩

theorem obligation3_rank_deficit_from_unique_absolute
    {A : Type} (absolute deficit : A → Prop) (u x : A)
    (unique : ∀ y, absolute y → y = u)
    (distinct : x ≠ u)
    (deficitIff : ∀ y, deficit y ↔ ¬ absolute y) :
    deficit x := by
  apply (deficitIff x).2
  intro hx
  exact distinct (unique x hx)

theorem obligation3_internal_denial_is_inconsistent
    {B M T : Prop} (b : B)
    (consequence : B → M) (internal : B → T)
    (decisive : B → T → ¬ M) : False :=
  decisive b (internal b) (consequence b)

theorem obligation4_internal_denial_is_inconsistent
    {B M T : Prop} (b : B)
    (consequence : B → M) (internal : B → T)
    (decisive : B → T → ¬ M) : False :=
  decisive b (internal b) (consequence b)

theorem obligation5_attribute_nonselfstanding_conflicts_with_denial
    {A : Type} (standsByItself : A → Prop) (attribute : A)
    (standingBySubject : ¬ standsByItself attribute)
    (deniesAllNonIndependence : ¬ (¬ standsByItself attribute)) :
    False :=
  deniesAllNonIndependence standingBySubject

end WaslFasl.ObligationsFirstFiveReassessment
""",encoding="utf-8")

def append_unique(path,marker,block):
    text=path.read_text(encoding="utf-8").rstrip()
    if marker not in text: path.write_text(text+"\n\n"+block.strip()+"\n",encoding="utf-8")

def update_scope():
    p=ROOT/"formal/scope.tsv"; text=p.read_text(encoding="utf-8").rstrip()
    lines=[
      "WaslFasl.ObligationsFirstFiveReassessment.obligation1_middle_gap_allows_direct_endpoint_relation\t18892F73 34E25652\tاختبار حاكم للإلزام 1: خلو الرتبة الوسطى لا ينفي علاقة طرفية مباشرة، ولذلك يبقى ق14 على التحقيق",
      "WaslFasl.ObligationsFirstFiveReassessment.obligation2_completed_totality_can_be_nonwellfounded\t1B65E3D1 4C99E481\tاختبار حاكم للإلزام 2: تمام الموجبات المحلية يجامع ترتيبا غير حسن التأسيس، ولذلك يبقى تعميم م11 على التحقيق",
      "WaslFasl.ObligationsFirstFiveReassessment.obligation3_rank_deficit_from_unique_absolute\t46E480F1 1DF69541\tإغلاق الإلزام 3 على معنى النقص الرتبي المحدد داخل ب بعد تصنيف تفرد المطلق ضمن ب",
      "WaslFasl.ObligationsFirstFiveReassessment.obligation3_internal_denial_is_inconsistent\t1DF69541\tامتناع جواب داخلي يحفظ ب ثم ينفي م مع ثبوت ب يستلزم م",
      "WaslFasl.ObligationsFirstFiveReassessment.obligation4_internal_denial_is_inconsistent\t7D245C2E 76F13CAE 39FEE971\tإغلاق الإلزام 4 على م المشائية التقنية ومنع الحسم الداخلي النافي",
      "WaslFasl.ObligationsFirstFiveReassessment.obligation5_attribute_nonselfstanding_conflicts_with_denial\t31328699 7A627784\tإغلاق الحزمة الأصلية في الإلزام 5 بالتناقض بين قيام الصفة لا بنفسها ونفي كل عدم استقلال قوامي"]
    for line in lines:
        if line.split("\t",1)[0] not in text: text+="\n"+line
    p.write_text(text+"\n",encoding="utf-8")

def update_historical_scope():
    p=ROOT/"review/obligations-full-closure-scope.tsv"; repl={
      "obligation1_total_annihilation_blocks_numerical_return":"نتيجة تاريخية جزئية فقط؛ لا تغلق مطلوب الإلزام 1 بعد استعادة عمومه، والحالة الحاكمة في obligations-first-five-reassessment.md",
      "obligation2_fixed_complete_basis_excludes_opposite":"نتيجة تاريخية جزئية فقط؛ لا تغلق مطلوب الإلزام 2 لأن تمام الموجب المحلي لا يثبت حسن تأسيس جميع جهات التوقف",
      "obligation3_rank_deficiency_is_conditional":"منسوخ في الحكم الحاكم؛ الإلزام 3 مغلق على النقص الرتبي التقني الأصلي بعد تصنيف تفرد المطلق ضمن ب",
      "obligation4_peripatetic_evil_requires_aptitude_bridge":"منسوخ في الحكم الحاكم؛ الإلزام 4 مغلق على م التقنية المعرفة داخليا من ب دون جسر أخلاقي زائد",
      "obligation5_distinct_intrinsic_attribute_needs_dependence_bridge":"حد تاريخي لمسلك الاعتماد فقط؛ الإلزام 5 مغلق على الحزمة الأصلية بتناقض عدم الاستقلال الصريح"}
    out=[]
    for line in p.read_text(encoding="utf-8").splitlines():
        cols=line.split("\t")
        for k,v in repl.items():
            if k in cols[0]: cols[2]=v
        out.append("\t".join(cols))
    p.write_text("\n".join(out)+"\n",encoding="utf-8")

def write_report():
    REPORT.write_text("""# إعادة تقييم الإلزامات الخمسة الأولى

هذه الدفعة حاكمة على تقارير الإغلاق الأقدم في الإلزامات 1–5 فقط. معيار الحكم هو ثبات منطوق الدعوى وعمومها كما في الأصل، مع استقلال كل إلزام عن أبواب الكتاب الأخرى. نتائج ObligationsFinalClosure القديمة تبقى لمماتها الجزئية الصحيحة، ولا تعد شهادة إغلاق إذا كانت تثبت نتيجة أخص من المطلوب الأصلي.

| الإلزام | الحكم | نتيجة الفحص |
| --- | --- | --- |
| 1 | مفتوح | المطلوب الأصلي باق. ق1 يطلب جهة وحدة عينية، لكن خلو الرتبة الوسطى لا ينفي بذاته جهة هوية طرفية مباشرة بين ر1 ور3. المبرهنة obligation1_middle_gap_allows_direct_endpoint_relation تحفظ طرفي العلاقة مع خلو الوسط، ولذلك أعيد ق14 والخاتمة إلى موضع التحقيق بدل الإغلاق المشروط الأخص. |
| 2 | مفتوح | المطلوب الأصلي هو الجبر العام. م6 وم7 تثبتان حكم تمام الموجب المحلي، لكن obligation2_completed_totality_can_be_nonwellfounded يثبت اجتماع تمام الموجبات المحلية مع ترتيب غير حسن التأسيس. لذلك أعيد م11 والخاتمة إلى موضع التحقيق في استيعاب السلسلة غير المنتهية من موجبات محلية تامة. |
| 3 | مغلق | ت5 لا يستخرج من عدم التناقض وحده؛ صنف بوصفه قيدا مصرحا في ب كما تقرره ت14. ومع تفرد المطلق داخل ب ومغايرة غيره يلزم عدم الإطلاق، وهو عين النقص الرتبي في ت8. وبما أن ب يستلزم م، يمتنع جواب داخلي يحفظ ب ثم ينفي م. |
| 4 | مغلق | م هي القصور العدمي اللازم للمرتبة المحدودة داخل الحزمة المشائية ب. بعد ثبوت ب يستلزم م، كل جواب داخلي لازم من ب يدعي لا م يولد م ولا م. حذف مسلك الدور والتسلسل غير اللازم، وفصل قبول م مع تفسير الحكمة عن نفي م. |
| 5 | مغلق | المطلوب يجمع صراحة صفات حقيقية قائمة بالذات لا بنفسها مع نفي كل عدم استقلال قوامي. ت3 ود6 تثبتان عدم استقلال الصفة في جهة القيام نفسها، فيناقض ذلك النفي العام مباشرة. لا يحتاج الإغلاق إلى جعل تغاير الصفة علة لافتقار الذات. |

## أثر الدفعة

أعيدت المراسي document:15463 وdocument:15497 وdocument:15534 وdocument:15629 إلى المطلوب الأصلي مع وسم موضع التحقيق، وأصلحت document:15705 وdocument:15726 وdocument:15770–15772 وdocument:15842–15843 على البراهين الداخلية المباشرة. الصورنة الحاكمة هي formal/ObligationsFirstFiveReassessment.lean.

بما أن الإلزامين 1 و2 لم يغلَقا على عمومهما الأصلي، لم يبدأ فحص الإلزام 6 وما بعده في هذه الدفعة.
""",encoding="utf-8")

def update_open():
    p=ROOT/"review/open-issues.md"; text=p.read_text(encoding="utf-8")
    start="## باب الإلزامات الثلاثة عشر — مغلق في المطالب المحررة"; end="إعادة بناء مشتركة لقبلي ٢ و٣:"
    a,b=text.index(start),text.index(end)
    block="""## باب الإلزامات — الحالة الحاكمة لأول خمسة

أعيد فحص الإلزامات 1–5 على منطوقها الأصلي. تقرير obligations-final-closure.md السابق تاريخي في هذه الخمسة حيث ضيق بعض الخواتيم، ولا يحكم الحالة الحالية.

| الإلزام | الحالة | محل التحقق |
| --- | --- | --- |
| 1 | **مفتوح** | إثبات أن الهوية العددية الطرفية بعد الانعدام التام تستلزم جهة وحدة عينية متصلة أو حاملا في الرتبة الوسطى؛ النموذج الصوري الحالي يمنع استنتاج ذلك من خلو الوسط وحده. |
| 2 | **مفتوح** | إثبات أن م11 يستوعب سلسلة غير حسنة التأسيس من موجبات محلية تامة، أو استخراج أصل قوامي حاسم من المواد الداخلية دون فرض زائد. |
| 3 | **مغلق على المطلوب التقني الأصلي** | تفرد المطلق جزء صريح من ب، ومنه يلزم عدم إطلاق المغاير وهو عين النقص الرتبي المحدد، ويمتنع نفي م مع حفظ ب. |
| 4 | **مغلق على المطلوب التقني الأصلي** | ثبت ب يستلزم م، فالحسم الداخلي النافي يولد التناقض مباشرة؛ تفسير الحكمة مع قبول م ليس نفيا لها. |
| 5 | **مغلق على الحزمة الأصلية** | ت3 ود6 تثبتان عدم استقلال الصفة في جهة القيام، والحزمة المطلوب ردها تنفي كل عدم استقلال قوامي، فيقع الخلف في الجهة نفسها. |

[التقرير الحاكم](obligations-first-five-reassessment.md)

الإلزامات 6–13 لم يعاد فحصها في هذه الدفعة، ولا ينقل إليها حكم الخمسة الأولى. وبما أن 1 و2 بقيا مفتوحين لم ينتقل العمل إلى 6 وما بعده.

"""
    p.write_text(text[:a]+block+text[b:],encoding="utf-8")

def update_logs():
    append_unique(ROOT/"review/REVISION-PLAN.md","## إعادة تقييم الإلزامات الخمسة الأولى","""## إعادة تقييم الإلزامات الخمسة الأولى

الحالة الحاكمة للدفعة 8 في الإلزامات 1–5 هي إعادة التقييم في obligations-first-five-reassessment.md: الإلزامان 1 و2 مفتوحان على عمومهما الأصلي بسبب فجوتين مصورتين، والإلزامات 3 و4 و5 مغلقة على مطالبها التقنية الأصلية بعد إصلاح المقدمات والحصر. لا يعد تضييق خاتمة الإلزام شهادة إغلاق. لم يبدأ فحص 6–13 لأن شرط الانتقال بعد تمام الخمسة لم يتحقق.""")
    append_unique(ROOT/"review/CONTINUATION.md","## إعادة تقييم الملحق — الإلزامات 1 إلى 5","""## إعادة تقييم الملحق — الإلزامات 1 إلى 5

استعيد عموم الإلزامين 1 و2 وأزيلا من الإغلاق: في 1 بقيت جهة الهوية الطرفية غير المتصلة غير مستبعدة، وفي 2 بقي حسن تأسيس جميع سلاسل الموجبات غير مشتق من تمام كل موجب محلي. أغلق 3 بعد جعل تفرد المطلق قيدا صريحا في ب لا نتيجة من م1، وأغلق 4 بحجة ب يستلزم م ومنع الحسم الداخلي النافي، وأغلق 5 بالتناقض المباشر بين قيام الصفة لا بنفسها ونفي كل عدم استقلال قوامي. الحالة والصورنة في review/obligations-first-five-reassessment.md وformal/ObligationsFirstFiveReassessment.lean. لم يبدأ الإلزام 6 لأن 1 و2 ما زالا مفتوحين.""")
    append_unique(ROOT/"review/accepted-edits.md","## إعادة تقييم الإلزامات 1–5","""## إعادة تقييم الإلزامات 1–5

- document:15463 وdocument:15497: استعادة مطلوب الإلزام 1 ووسم جسر الهوية الطرفية غير المتصلة موضع تحقيق.
- document:15534 وdocument:15629: استعادة مطلوب الإلزام 2 وفصل تمام الموجب المحلي عن حسن تأسيس جميع جهات التوقف.
- document:15705 وdocument:15726: تصنيف تفرد المطلق ضمن ب وإغلاق النقص الرتبي التقني مع حفظ ب.
- document:15770–15772: استبدال الدور والتسلسل بحجة الاستلزام المباشر وإغلاق م المشائية التقنية.
- document:15842–15843: رد الحزمة الأصلية مباشرة من ت3 ود6 ونفي عدم الاستقلال القوامي.
- الحالة: 1 و2 مفتوحان، 3 و4 و5 مغلقة على منطوقها الأصلي. لم يبدأ 6 وما بعده.""")

def main():
    update_ledger(); patch_reviewed_word(); write_formal(); update_scope(); update_historical_scope(); write_report(); update_open(); update_logs()
    print("Prepared obligations 1-5 reassessment.")

if __name__=="__main__":
    main()
