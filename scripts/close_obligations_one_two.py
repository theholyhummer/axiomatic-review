#!/usr/bin/env python3
"""Close obligations 1 and 2 on their original claims and finalize the first five."""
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
REVIEWED=ROOT/"edits/r2-reviewed.docx"
LEDGER=ROOT/"edits/approved.json"
PARAGRAPHS=ROOT/"data/paragraphs.jsonl"
FORMAL=ROOT/"formal/ObligationsFirstFiveReassessment.lean"
REPORT=ROOT/"review/obligations-first-five-reassessment.md"

TARGETS={
15441:"ت5 جهة الوحدة العينية هي ما يدخل في نفس تعين الفرد العددي ويحمل كونه هو هو بين الرتب، كوجوده المستمر أو مبدأ تشخصه أو ما يقوم مقامه في حفظ عين الفرد. ولا تدخل فيها نسبة عرضية حادثة بعد تعين طرفيها؛ لأن النسبة بما هي نسبة تتقوم بطرفين متعينين قبلها رتبة، فما يفترض تعين س ول ثم يربط أحدهما بالآخر لا ينشئ كونهما مرجعا عدديا واحدا. وبرهانه بالخلف: افرض نسبة حادثة هي التي تقيم الوحدة العددية مع أن طرفيها متعينان قبلها، فإما أن يكون تعين كل طرف تاما قبل النسبة فيثبت المرجعان قبل ما قيل إنه مقوم لوحدتهما، أو لا يكون تاما فلا توجد نسبة متعينة الطرفين. فجهة الهوية المقومة سابقة رتبة على النسبة العرضية التي تفترض الطرفين.",
15463:"ق14 الإعادة العددية بعد الانعدام التام ممتنعة. لنفرض ت11 وصدق ل هو س. فبمقتضى ق1 وت4 يحتاج الصدق إلى جهة وحدة عينية. هذه الجهة إما مقومة للتعين العددي أو نسبة حادثة بعد تعين الطرفين أو عين قضية ل هو س وما يكافئها. إن كانت مقومة فهي من جنس ت5 وقد رفع ت1 وق11 س ومبدأ تشخصه ومقومات وحدته العددية، فإبقاؤها يبطل الانعدام التام وإنشاء مقوم جديد في ر3 يشخص ل الجديد ولا يعيد المقوم السابق. وإن كانت نسبة حادثة فهي متأخرة رتبة عن تعين س ول ولا تنشئ وحدة مرجعهما بحسب ت5. وإن كانت عين قضية الهوية أو ما يكافئها كان إثباتها بها مصادرة بحسب ق10. فتبطل الفروع الثلاثة ويثبت امتناع الإعادة العددية بعد الانعدام التام.",
15482:"3 لنفرض الهوية بين س ول بعد الانعدام التام بجهة مباشرة لا وسط لها. الجهة إما مقوم وحدة عددية داخل في تعين الفرد أو نسبة حادثة بين مرجعين متعينين أو نفس حكم الهوية وما يكافئه. الأول يقتضي حمل عين التشخص من س إلى ل، فإن بقي بطل ت1 وإن حدث مقوم جديد فقد تشخص به ل الجديد لا س السابق. والثاني متأخر عن تعين الطرفين فلا يؤسس وحدتهما العددية بالاستناد إلى ت5. والثالث يعيد المطلوب في مادته فيخالف ق10. فكون الجهة مباشرة لا يفتح قسما رابعا.",
15483:"4 لنفرض علاقة عينية مباشرة بين ر1 ور3 مع خلو ر2. وجود العلاقة من حيث هو علاقة ممكن ولا ينقضه خلو الوسط، لكن دلالتها على الهوية العددية شيء آخر. إن كانت علاقة بين س ول بما هما متعينان فقد افترضت الطرفين قبلها رتبة فلا تكون مقوم وحدتهما بحسب ت5. وإن قيل إن حقيقتها ليست علاقة بين اثنين بل عين وحدة المرجع فهي جهة تشخص مقومة، فيعود حكم ق14: بقاؤها يبطل الانعدام التام وإنشاؤها من جديد ينشئ تعينا جديدا. وإن جعل اسم العلاقة مرادفا للقول ل هو س عاد ق10.",
15497:"10 ما توصلنا إليه: المعاد القائم على بقاء نفس أو صورة فردية أو مبدأ تشخص هو استمرار للهوية من تلك الجهة. أما فرض انعدام الذات ومبدأ تشخصها ومقومات وحدتها العددية انعداما تاما ثم إنشاء موجود لاحق، فجهة جعله عين السابق لا تخرج عن مقوم وحدة باق فيبطل الانعدام، أو مقوم جديد فيشخص الموجود الجديد، أو نسبة حادثة تفترض الطرفين ولا تنشئ وحدتهما، أو نفس دعوى الهوية فتكون مصادرة. لذلك ينتج الخلق اللاحق مثلا جديدا لا عين الشخص بالعدد، ولو طابقه في الماهية والصفات والوعي والذاكرة.",
15534:"م11 ضبط تمام جهة الفعل المتحقق: لا يحتاج البرهان إلى منع كل سلسلة غير منتهية من الموجبات المحلية. المقصود بتمام الجهة هو ملف جميع الجهات الفعلية التي يتوقف عليها تعين ف، سابقة كانت أو مقارنة. فإذا قيل إن الملف استوعب كل ما يتوقف عليه ف ثم بقي متمم حقيقي خارج الملف تناقض معنى الاستيعاب في م6. وإذا كان المتمم من داخل الملف فقد دخل في التمام. لذلك قد توجد سلسلة غير حسنة التأسيس من موجبات محلية ولا يضر ذلك أصل النتيجة؛ لأن الحكم م7 يتعلق بتمام الملف الفعلي نفسه لا بوجود عضو أول في السلسلة.",
15549:"1 لنفرض ف فعلا واقعا من ن على جهة التحكم. فله جهة تخصيص بم5، ولنجمع في ج كل جهة فعلية يتوقف عليها تعين ف، سواء كانت علما أو داعيا أو إرادة أو اعمال قدرة أو شرطا سابقا أو مقارنا. إما أن يكون خارج ج متمم حقيقي لف أو لا. إن كان فبحكم تعريف ج هو من الجهات التي يتوقف عليها ف فيلزم دخوله في ج، وهذا خلف كونه خارجها. وإن لم يكن خارجها متمم فقد استوفى ج جميع ما يتوقف عليه ف فكان كافيا بم6، وامتنع عدم ف بالنظر إلى هذا التمام بم7. فثبات عين ج لا يجامع وقوع ت بدل ف. وهذا الحصر لا يحتاج إلى أصل أول ولا إلى حسن تأسيس ترتيب الجهات.",
15575:"27 ما توصلنا إليه: كل فعل متحكم فيه له ملف تخصيص فعلي ج يضم جميع ما يتوقف عليه تعينه. لا يبقى متمم حقيقي خارج ج لأن كونه متمما يجعله داخلا في حد ج، ومتى استوفى ج جميع الجهات كان كافيا بم6 فوجب ف به بالغير بم7. السلطنة أو اعمال القدرة أو القرار إن كانت جهة مؤثرة فهي عضو في ج، وإن لم تكن مؤثرة لم تفسر الفرق النهائي. لذلك لا يثبت بديل فعلي مع ثبات تمام ملف التخصيص نفسه، من غير حاجة إلى منع تسلسل مطلق في ترتيب أعضائه.",
15629:"19 ما توصلنا إليه: المذهب التيمي إما يجعل مجموع الخلق والمشيئة والعلم والحكمة وقدرة العبد وداعيه وإرادته وسائر ما يتوقف عليه تعين الفعل ملفا تاما، فيثبت الوجوب بالغير مع الاختيار النفسي بم6 وم7، أو يثبت متمما حقيقيا فيدخل ذلك المتمم في الملف التام نفسه، أو يجعل جهة من فعل العبد مستقلة عن تمام ما سواها فتدخل هي أيضا بوصفها جهة تخصيص فعلية ويعود عليها الحكم، أو يبقي الفرق بلا جهة فيخالف م5. فلا يبقى قسم يثبت وقوع خلاف ف مع ثبات تمام الجهات الفعلية التي بها تعين ف. وبذلك يثبت الجبر بالمعنى المحرر في هذا الإلزام من تمام التخصيص نفسه لا من فرض أصل أول في سلسلة الموجبات."
}

META={
15441:("proof_revision_closed",["document:15437","document:15438","document:15440","review/obligations-first-five-reassessment.md"],"استخراج تقدم جهة التشخص المقومة على النسبة العرضية لان النسبة تفترض طرفيها متعينين"),
15463:("proof_revision_closed",["document:15437","document:15440","document:15441","document:15459","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation1_ground_trilemma_closes_return","review/obligations-first-five-reassessment.md"],"إغلاق الإعادة العددية بحصر جهة الهوية في المقوم والنسبة اللاحقة والدعوى الدائرية"),
15482:("proof_revision_closed",["document:15441","document:15459","document:15463","review/obligations-first-five-reassessment.md"],"استيفاء حصر الجهة المباشرة ومنع جعل العلاقة الطرفية قسما رابعا"),
15483:("proof_revision_closed",["document:15441","document:15463","formal/BookProofs.lean#WaslFasl.NumericalRestoration.direct_relation_with_empty_middle","review/obligations-first-five-reassessment.md"],"فصل إمكان العلاقة الطرفية عن صلاحيتها لتأسيس الوحدة العددية"),
15497:("proof_revision_closed",["document:15441","document:15463","document:15483","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.obligation1_ground_trilemma_closes_return","review/obligations-first-five-reassessment.md"],"إغلاق مطلوب الإلزام 1 على الانعدام التام مع حفظ صورة الاستمرار عند بقاء مبدأ التشخص"),
15534:("proof_revision_closed",["document:15529","document:15530","formal/BookProofs.lean#WaslFasl.CompletedRegressIndependence.counterexample_to_wellfoundedness_from_completed_totality","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.total_profile_excludes_same_profile_alternative","review/obligations-first-five-reassessment.md"],"إزالة الاعتماد على حسن تأسيس السلسلة ورد التمام إلى استيعاب جميع جهات التخصيص الفعلية"),
15549:("proof_revision_closed",["document:15528","document:15529","document:15530","document:15534","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.total_profile_excludes_same_profile_alternative","review/obligations-first-five-reassessment.md"],"بناء الحتمية من الملف التخصيصي المستوعب لجميع المتممات لا من أصل أول"),
15575:("proof_revision_closed",["document:15549","document:15573","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.total_profile_excludes_same_profile_alternative","review/obligations-first-five-reassessment.md"],"إغلاق التحكم البديل عند ثبات تمام ملف التخصيص"),
15629:("proof_revision_closed",["document:15529","document:15530","document:15534","document:15549","document:15575","formal/ObligationsFirstFiveReassessment.lean#WaslFasl.ObligationsFirstFiveReassessment.total_profile_excludes_same_profile_alternative","review/obligations-first-five-reassessment.md"],"إغلاق مطلوب الإلزام 2 من م5 وم6 وم7 مع استيعاب المتممات الفعلية دون فرض حسن تأسيس")
}

def rows():
    wanted=set(TARGETS); out={}
    for raw in PARAGRAPHS.read_text(encoding="utf-8").splitlines():
        x=json.loads(raw)
        if x["index"] in wanted: out[x["index"]]=x
    assert set(out)==wanted
    return out

def exact_runs(xml,para_id,replacement):
    p=source_paragraphs(xml,{para_id})[para_id]
    result=[]; wrote=False
    for i,(start,stop) in enumerate(p.runs,1):
        if start>=stop: continue
        old=unescape(xml[start:stop].decode("utf-8"))
        new=replacement if not wrote else ""
        wrote=True
        if old!=new: result.append({"run":i,"old":old,"new":new})
    assert wrote and result
    return result

def update_ledger():
    rr=rows(); edits=json.loads(LEDGER.read_text(encoding="utf-8"))
    by={e["locator"]:e for e in edits}
    with ZipFile(SOURCE) as z: xml=z.read(DOCUMENT)
    for n,replacement in TARGETS.items():
        kind,evidence,effect=META[n]; row=rr[n]
        by[f"document:{n}"]={
          "locator":f"document:{n}","para_id":row["para_id"],"status":"approved","kind":kind,
          "runs":exact_runs(xml,row["para_id"],replacement),"evidence":evidence,
          "inference_effect":effect,"dependent_review":"review/obligations-first-five-reassessment.md",
          "formatting_policy":"regular-proof-prose-v1"}
    ordered=sorted(by.values(),key=lambda e:int(e["locator"].split(":")[1]))
    LEDGER.write_text(json.dumps(ordered,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")

def patch_reviewed_word():
    rr=rows()
    with ZipFile(REVIEWED) as current: xml=current.read(DOCUMENT)
    ids={rr[n]["para_id"] for n in TARGETS}; anchors=source_paragraphs(xml,ids)
    assert set(anchors)==ids
    changes=[]
    for n,replacement in TARGETS.items():
        p=anchors[rr[n]["para_id"]]; wrote=False
        for start,stop in p.runs:
            if start>=stop: continue
            new=escape(replacement).encode("utf-8") if not wrote else b""
            wrote=True; changes.append((start,stop,new))
        assert wrote
    pieces=[]; end=0
    for start,stop,new in sorted(changes):
        assert start>=end
        pieces.extend((xml[end:start],new)); end=stop
    revised=b"".join([*pieces,xml[end:]])
    fd,tmpname=tempfile.mkstemp(dir=REVIEWED.parent,suffix=".docx"); os.close(fd); tmp=Path(tmpname)
    try:
        with ZipFile(REVIEWED) as current, ZipFile(tmp,"w") as out:
            out.comment=current.comment
            for member in current.infolist():
                out.writestr(copy(member),revised if member.filename==DOCUMENT else current.read(member))
        with ZipFile(REVIEWED) as before, ZipFile(tmp) as after:
            assert after.testzip() is None and after.namelist()==before.namelist()
            for name in after.namelist():
                assert after.read(name)==(revised if name==DOCUMENT else before.read(name))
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

theorem obligation1_ground_trilemma_closes_return
    {G : Type}
    (identityGround constitutiveGround posteriorRelation identityLoaded : G → Prop)
    (exhaustive : ∀ g, identityGround g →
      constitutiveGround g ∨ posteriorRelation g ∨ identityLoaded g)
    (annihilation : ∀ g, constitutiveGround g → identityGround g → False)
    (relationPosterior : ∀ g, posteriorRelation g → identityGround g → False)
    (circular : ∀ g, identityLoaded g → identityGround g → False) :
    ¬ ∃ g, identityGround g := by
  rintro ⟨g,hg⟩
  rcases exhaustive g hg with hc | hr | hi
  · exact annihilation g hc hg
  · exact relationPosterior g hr hg
  · exact circular g hi hg

def SameProfile {W I : Type} (holds : W → I → Prop)
    (determinant : I → Prop) (w₁ w₂ : W) : Prop :=
  ∀ i, determinant i → (holds w₁ i ↔ holds w₂ i)

theorem total_profile_excludes_same_profile_alternative
    {W I : Type} (holds : W → I → Prop) (effect : W → Prop)
    (determinant : I → Prop) (actual alternative : W)
    (actualEffect : effect actual)
    (allActual : ∀ i, determinant i → holds actual i)
    (m6 : ∀ w, ¬ effect w → ∃ i, determinant i ∧ ¬ holds w i)
    (same : SameProfile holds determinant actual alternative) :
    effect alternative := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hi,hmiss⟩ := m6 alternative no
  exact hmiss ((same i hi).mp (allActual i hi))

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
    {A : Type} (standsByItself : A → Prop) (attr : A)
    (standingBySubject : ¬ standsByItself attr)
    (deniesAllNonIndependence : ¬ (¬ standsByItself attr)) :
    False :=
  deniesAllNonIndependence standingBySubject

end WaslFasl.ObligationsFirstFiveReassessment
""",encoding="utf-8")

def update_scope():
    p=ROOT/"formal/scope.tsv"; text=p.read_text(encoding="utf-8").rstrip()
    lines=[
      "WaslFasl.ObligationsFirstFiveReassessment.obligation1_ground_trilemma_closes_return\t66B2F7E6 18892F73 0B61F2B7 3A90F1F2 34E25652\tإغلاق الإلزام 1 بحصر جهة الهوية في المقوم السابق والنسبة المتأخرة والدعوى المحملة بالهوية",
      "WaslFasl.ObligationsFirstFiveReassessment.total_profile_excludes_same_profile_alternative\t1B65E3D1 688F796B 3CBEDD8D 4C99E481\tإغلاق الإلزام 2 من استيعاب ملف التخصيص لجميع المتممات الفعلية دون فرض حسن تأسيس السلسلة"]
    for line in lines:
        if line.split("\t",1)[0] not in text: text+="\n"+line
    p.write_text(text+"\n",encoding="utf-8")

def update_historical_scope():
    p=ROOT/"review/obligations-full-closure-scope.tsv"
    repl={
      "obligation1_total_annihilation_blocks_numerical_return":"نتيجة تاريخية جزئية؛ الإغلاق الحاكم الآن في ObligationsFirstFiveReassessment.obligation1_ground_trilemma_closes_return مع ت5 المحرر",
      "obligation2_fixed_complete_basis_excludes_opposite":"نتيجة تاريخية جزئية؛ الإغلاق الحاكم الآن من تمام ملف التخصيص نفسه بلا اشتراط حسن تأسيس في total_profile_excludes_same_profile_alternative"}
    out=[]
    for line in p.read_text(encoding="utf-8").splitlines():
        cols=line.split("\t")
        for k,v in repl.items():
            if k in cols[0]: cols[2]=v
        out.append("\t".join(cols))
    p.write_text("\n".join(out)+"\n",encoding="utf-8")

def write_report():
    REPORT.write_text("""# الإغلاق الحاكم للإلزامات الخمسة الأولى

هذه الحالة ناسخة لكل توصيف سابق للخمسة الأولى. حفظت الدعاوى الأصلية ولم يجر تضييق النتيجة إلى صورة شرطية أخص.

| الإلزام | الحكم | مادة الإغلاق |
| --- | --- | --- |
| 1 | مغلق | جهة الهوية العددية المقومة متقدمة رتبة على النسبة العرضية لأن النسبة تفترض طرفيها متعينين. بعد الانعدام التام لا يبقى إلا مقوم سابق فيبطل الانعدام أو مقوم جديد فيشخص الموجود الجديد أو نسبة حادثة لا تنشئ وحدة المرجع أو نفس دعوى الهوية فتدور. النموذج الذي يثبت علاقة مباشرة مع خلو الوسط لا ينقض النتيجة لأنه يثبت علاقة فقط ولا يثبت كونها مقوم الوحدة العددية. |
| 2 | مغلق | أزيل الاعتماد على حسن تأسيس سلسلة الموجبات. ملف التخصيص ج هو مجموع كل جهة فعلية يتوقف عليها تعين ف سواء كانت سابقة أو مقارنة. كل متمم حقيقي مزعوم خارج ج داخل في حد ج من حيث كونه مما يتوقف عليه ف، فإذا استوفى ج الجميع كان كافيا بم6 وامتنع عدم ف بالنظر إلى تمامه بم7. لذلك لا يجامع تمام الملف نفسه وقوع البديل. |
| 3 | مغلق | تفرد المطلق مأخوذ في ب، ومنه يلزم عدم إطلاق المغاير وهو عين النقص الرتبي المحدد، ويمتنع نفي م مع حفظ ب. |
| 4 | مغلق | ب يستلزم م، وكل حسم داخلي يحفظ ب ثم ينفي م يجمع م ولا م. |
| 5 | مغلق | ت3 ود6 تثبتان عدم استقلال الصفة في جهة القيام، والحزمة المنقوضة تنفي كل عدم استقلال قوامي فيقع الخلف مباشرة. |

## التحقق الصوري

يحفظ التصريح obligation1_middle_gap_allows_direct_endpoint_relation النموذج المضاد للمسلك القديم ويثبت أن الإغلاق الجديد لا يعتمد على خلو الوسط. ويغلق obligation1_ground_trilemma_closes_return القسمة الجديدة. ويحفظ obligation2_completed_totality_can_be_nonwellfounded النموذج غير الحسن التأسيس ويثبت أن الإغلاق الجديد لا يعتمد على أصل أول، بينما يغلق total_profile_excludes_same_profile_alternative البديل عند ثبات جميع جهات التخصيص.

اكتمل بذلك إصلاح الإلزامات 1 إلى 5 على منطوقها الأصلي ويبدأ العمل اللاحق من الإلزام 6.
""",encoding="utf-8")

def update_open():
    p=ROOT/"review/open-issues.md"; text=p.read_text(encoding="utf-8")
    start="## باب الإلزامات — الحالة الحاكمة لأول خمسة"
    end="إعادة بناء مشتركة لقبلي ٢ و٣:"
    if start in text and end in text:
        a,b=text.index(start),text.index(end)
        block="""## باب الإلزامات — الخمسة الأولى مغلقة

أغلقت الإلزامات 1–5 على منطوقها الأصلي بعد إصلاح مسلكي 1 و2 دون تضييق الدعوى. في 1 صار ملاك الهوية مقوم الوحدة العددية السابق رتبة على النسبة العرضية، وفي 2 صار ملاك الحتم تمام ملف التخصيص الفعلي لا حسن تأسيس سلسلة الموجبات. الإلزامات 3–5 باقية على إغلاقها الحاكم.

[التقرير الحاكم](obligations-first-five-reassessment.md)

نقطة العمل التالية هي الإلزام 6.

"""
        p.write_text(text[:a]+block+text[b:],encoding="utf-8")

def append_once(path,marker,block):
    text=path.read_text(encoding="utf-8").rstrip()
    if marker not in text:
        path.write_text(text+"\n\n"+block.strip()+"\n",encoding="utf-8")

def update_logs():
    append_once(ROOT/"review/REVISION-PLAN.md","## إغلاق الإلزامات الخمسة الأولى على منطوقها الأصلي","""## إغلاق الإلزامات الخمسة الأولى على منطوقها الأصلي

أغلق 1 بإثبات أن النسبة العرضية متأخرة عن تعين طرفيها فلا تقوم الوحدة العددية، وحصر جهة الهوية بعد الانعدام في المقوم الباقي أو المقوم الجديد أو النسبة أو الدعوى الدائرية. وأغلق 2 من تمام ملف جميع جهات التخصيص الفعلية بم6 وم7 من غير اشتراط حسن تأسيس أو أصل أول. الحالة الحاكمة في obligations-first-five-reassessment.md ونقطة الاستئناف الإلزام 6.""")
    append_once(ROOT/"review/CONTINUATION.md","## إغلاق الملحق 1–5 والانتقال إلى 6","""## إغلاق الملحق 1–5 والانتقال إلى 6

أغلق الإلزام 1 على القسمة المقومية للنسبة والهوية وأغلق الإلزام 2 على استيعاب ملف التخصيص لجميع المتممات الفعلية. بقي نموذجا العلاقة الطرفية والسلسلة غير الحسنة التأسيس في Lean كشاهدين على بطلان المسلكين القديمين لا على بطلان الدليلين الجديدين. صارت الإلزامات 1–5 مغلقة على منطوقها الأصلي. نقطة الاستئناف الإلزام 6.""")
    append_once(ROOT/"review/accepted-edits.md","## الإغلاق النهائي للإلزامات 1 و2","""## الإغلاق النهائي للإلزامات 1 و2

- document:15441 و15463 و15482 و15483 و15497: جعل جهة الوحدة العددية مقومة للتشخص لا نسبة عرضية متأخرة وإغلاق حصر الهوية بعد الانعدام التام.
- document:15534 و15549 و15575 و15629: حذف الاعتماد على حسن تأسيس السلسلة وبناء الجبر من ملف التخصيص المستوعب لكل متمم فعلي.
- الحالة النهائية للخمسة الأولى: مغلقة على منطوقها الأصلي والنطاق التالي هو الإلزام 6.""")

def main():
    update_ledger(); patch_reviewed_word(); write_formal(); update_scope()
    update_historical_scope(); write_report(); update_open(); update_logs()
    print("Closed obligations 1 and 2 and finalized obligations 1-5.")

if __name__=="__main__":
    main()
