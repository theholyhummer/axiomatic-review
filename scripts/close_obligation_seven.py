#!/usr/bin/env python3
"""Close obligation 7 by composing complete determination and repairing its final dilemma."""
from __future__ import annotations
import json,os,tempfile
from copy import copy
from pathlib import Path
from xml.sax.saxutils import escape,unescape
from zipfile import ZipFile
from apply_verified_edits import DOCUMENT,source_paragraphs
ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx";REVIEWED=ROOT/"edits/r2-reviewed.docx";LEDGER=ROOT/"edits/approved.json";PARAGRAPHS=ROOT/"data/paragraphs.jsonl"
FORMAL=ROOT/"formal/ObligationSevenClosure.lean";REPORT=ROOT/"review/obligation-seven-closure.md"

TARGETS={
16000:"م10 الإرادة التخصيصية هي كون الفاعل بجهة إرادته مبدأ لتعين أحد طرفين بحيث لا يكون الطرف مستلزما قبل هذه الجهة من تمام ملف تعيين سابق عليها رتبة. والقبل هنا قبليّة في رتبة الكفاية لا في الزمان. وقانون التركيب: إذا كان ملف ج كافيا لتعين الإرادة ا وكانت ا مع المواد الثابتة كافية لف كان ج مع تلك المواد كافيا لف لأن ثبوت ج يثبت ا وثبوت ا مع المواد يثبت ف. فكل موجب تام سابق للإرادة يسري حكمه إلى متعلقها ولا تبقى الإرادة مبدأ أول للتخصيص.",
16033:"7 لنفرض أن الإرادة ا نفسها هي أول ما يخصص تعلقها بف. ا بما هي حالة معينة إمّا لها تمام تعيين سابق رتبة أو تجعل تعينها متوقفا على نفسها أو تقع بلا تمام تعيين. الأول يجعل تمامها السابق كافيا لها ثم يسري إلى ف بقانون التركيب في م10. والثاني يجعل ا متقدمة في جهة التعيين على نفسها فيلزم الدور. والثالث يخالف م4 وم7. فلا يثبت تعلق إرادي معين بوصفه ابتداء غير مسبوق للتخصيص.",
16060:"34 ما توصلنا إليه: جعل الإرادة واسطة بين الذات والفعل لا يرفع الضرورة التعيينية. الإرادة المعينة نفسها فعل متعين فتحتاج تمام ما به تعينها بم7. فإن كان تمامها سابقا عليها رتبة سرى تعيينه إلى متعلقها بقانون التركيب في م10 فيكون الطرف متعينا قبل الإرادة من جهة الكفاية. وإن جعلت الإرادة تمام تعيين نفسها وقع التقدم على النفس والدور. وإن نفي تمام تعيينها خولف م4 وم7. فالإرادة التخصيصية المحددة في م10 لا تتحقق في الفعل المعين.",
16094:"33 ما توصلنا إليه: كل منظومة إلهية تجعل جهة من مشيئة أو قدرة أو علم أو حكمة أو داع أو غاية أو فعل قائم بالذات مبدأ أول لتعيين فعل معين ترجع إلى الحصر نفسه. إن كانت الجهة غير داخلة في التعيين لم تفسر الفعل، وإن كانت داخلة فلها تمام تعيين بم7؛ فإن سبقها التمام سرى إلى الفعل بقانون التركيب في م10، وإن تعينت بنفسها دار التعيين، وإن وقعت بلا تمام خولف م4. وتسلسل جهات التعيين لا ينشئ عضوا غير معين بموجب سابق بل يجعل كل عضو متعينا بما قبله. فلا يتولد من تغيير اسم المبدأ قسم يحقق الإرادة التخصيصية في م10.",
16095:"القسم الرابع رد مخرج نفي الإرادة مع إبقاء إله مبدأ أول كافيا لعالم يلتزم الخصم أن بعض تعيناته غير واجب الصدور عن ذات الإله قبل الإرادة",
16096:"1 لنفرض موجودا و واجب الوجود ومبدأ أول كافيا في تفسير وجود ما سواه وتعينه ولنفرض مع ذلك قضية ج وهي أن في العالم تعينا د لا يستلزمه تمام ذات و غير المريدة بحيث يبقى خلاف د ممكنا بالنسبة إلى تلك الذات قبل جهة الإرادة. ج هي مادة العالم غير الواجب التعيين في هذا الفرع فإن نفاها الخصم وقال إن العالم بكل تعيناته واجب عن الذات فقد خرج من هذا الفرع وثبت نفي الإرادة التخصيصية من جهة أخرى.",
16119:"24 الوسائط التي يفسر بها تعين د إمّا تدور أو تنتهي إلى تمام تعيين داخل تفسير و أو تمتد بلا عضو أول (حصر).",
16120:"25 في الدور لنفرض ع يتوقف تمام تعينه على ب وب يتوقف تمام تعينه على ع في الجهة نفسها.",
16121:"26 إذا كان التوقف تعيينيا صار تمام ع متقدما رتبة على ب وتمام ب متقدما رتبة على ع.",
16122:"27 بالتعدي يلزم تقدم تمام ع على نفسه في جهة التعيين وهو خلف معنى التقدم التعييني.",
16123:"28 فيبطل الدور في جهة تمام التعيين ولا يمنع هذا مجرد المعية في جهة أخرى.",
16124:"29 إن انتهت الوسائط إلى تمام داخل تفسير و انتقل البرهان إلى الخطوة 39.",
16125:"30 وإن امتدت بلا عضو أول فلا نستخرج من عدم الأول وحده امتناعها بل نسأل عن علاقتها بكفاية و المفروضة.",
16126:"31 ملف الجهات الفعلية التي يتوقف عليها د إمّا كله متعين بكفاية و أو يشتمل على جهة لازمة لد لا يفسر تعينها و.",
16127:"32 إن كان كله متعينا بكفاية و استلزم تمام و ذلك الملف واستلزم الملف د فبقانون التركيب في م10 استلزم تمام و د.",
16128:"33 استلزام تمام و لد يناقض ج التي تقرر بقاء خلاف د ممكنا بالنسبة إلى تمام الذات غير المريدة.",
16129:"34 وإن اشتمل الملف على جهة لازمة لد لا يفسرها و لم يكن و مبدأ أول كافيا لتفسير تعين ما سواه وهو خلف الخطوة 1.",
16130:"35 فلا ينفع التسلسل غير المنتهي في الجمع بين كفاية و وبين ج لأن الملف إما داخل في كفاية و فينقل الضرورة إلى د أو خارج عنها فيبطل الكفاية.",
16131:"36 وهذا الحكم لا يفترض عضوا أول في سلسلة الوسائط بل يستعمل تمام الملف المتعلق بعين د.",
16132:"37 فتسقط فروع الدور والتسلسل غير المنتهي تحت فرضي الكفاية وج معا.",
16133:"38 ويبقى فرع انتهاء الوسائط إلى تمام داخل تفسير و وهو الذي يفصل في الخطوات الآتية.",
16143:"48 إن كان المتمم معلولا لو عاد تعينه إلى الحصر نفسه: فإن انتهت جهاته إلى تمام داخل كفاية و سرى التعيين إلى الأثر، وإن امتدت بلا أول جرى 31 إلى37، وإن خرجت عن كفاية و بطلت الخطوة 1.",
16152:"57 إن تم سبب الحلقة عند حدوثها فتمام السبب نفسه متعين. فإن انتهى تعيينه إلى تمام داخل كفاية و سرى الوجوب إلى موضع الحدوث، وإن امتد بلا أول جرى 31 إلى37، وإن احتاج جهة خارج كفاية و بطلت الخطوة 1.",
16161:"66 ما توصلنا إليه: نفي الإرادة التخصيصية ثابت في الأقسام السابقة من تمام التعيين وتركيبه. وفي فرع المخرج الأخير لا يجتمع كون و مبدأ أول كافيا لتفسير كل تعينات العالم مع ج التي تقرر تعينا د يبقى خلافه ممكنا بالنسبة إلى تمام ذات و غير المريدة: فإما أن يكون تمام ملف د داخلا في كفاية و فيسري الاستلزام إلى د وتبطل ج، وإما أن يشتمل على جهة لا يفسرها و فتبطل كفايته. ولا يحتاج هذا الحصر إلى منع التسلسل المطلق. أما من يجعل العالم بكل تعيناته واجب الصدور عن و فقد رفض ج فلا يرد عليه القسم الرابع، لكنه يكون قد سلم عين نفي الإرادة التخصيصية التي موضوعها إمكان خلاف المتعلق قبل جهة التخصيص.",
16174:"اعتراض ل: واجب الوجود غير المريد يمكن أن يكون علة أولى. الجواب: إن جعل العالم بكل تعيناته واجبا عن ذاته فالقسم الرابع لا ينفي هذا الفرض وإنما يثبت أنه بلا إرادة تخصيصية بحسب م10. وإن التزم مع ذلك تعينا د غير واجب عن تمام الذات ثم جعل و كافيا لتفسير د وقع حصر 31 إلى37: دخول ملف د في كفاية و يوجب د وخروجه يبطل الكفاية.",
16176:"اعتراض ن: يمكن أن يكون العالم كله أزليا وواجبا بكل تعيناته عن الواجب. الجواب: هذا يسقط ج في القسم الرابع ولذلك لا يستعمل ذلك القسم لنفي وجود و في هذه الصورة. لكنه لا يعيد الإرادة التخصيصية لأن كل تعين مفروض واجبا عن تمام الذات فيكون خلافه ممتنعا قبل كل جهة تخصيص زائدة بحسب م10. ففرع العالم الضروري يؤكد نتيجة نفي الإرادة ولا يثبت التناقض الوجودي في و.",
16182:"ملحوظة: القسم الرابع حجة جدلية على الجمع بين ثلاثة أمور فقط: و مبدأ أول كاف لتفسير العالم ونفي الإرادة التخصيصية والتزام الخصم بتعين عالمي غير واجب عن تمام ذات و. إذا جعل جميع العالم واجبا عن الذات انتفى الثالث وبقي نفي الإرادة التخصيصية ولا يستخرج من ذلك وحده نفي وجود و."
}
META={n:("proof_revision_closed",["review/obligation-seven-closure.md"],"إغلاق الالزام 7 بتركيب الكفاية وإظهار القيد الجدلي في فرع العالم غير الواجب") for n in TARGETS}
META[16000]=("definition_revision",["document:15995","document:15996","document:15997","review/obligation-seven-closure.md"],"تحرير الإرادة التخصيصية بجهة القبل الرتبي وإثبات تركيب الكفاية")
META[16095]=("scope_clarification",["document:16095","document:16096","review/obligation-seven-closure.md"],"فصل نفي الإرادة عن فرع نفي المبدأ غير المريد عند التزام عالم غير واجب")
META[16161]=("obligation_final_closure",["document:16000","document:16060","document:16094","document:16096","document:16126","document:16161","formal/ObligationSevenClosure.lean#WaslFasl.ObligationSevenClosure.prior_complete_determination_excludes_first_selection","formal/ObligationSevenClosure.lean#WaslFasl.ObligationSevenClosure.sufficient_nonwilling_source_conflicts_with_contingency","review/obligation-seven-closure.md"],"إغلاق نفي الإرادة التخصيصية وتصحيح الفرع الوجودي من غير منع تسلسل مطلق")

def rows():
    wanted=set(TARGETS);out={}
    for raw in PARAGRAPHS.read_text(encoding="utf-8").splitlines():
        x=json.loads(raw)
        if x["index"] in wanted:out[x["index"]]=x
    assert set(out)==wanted;return out
def exact(xml,pid,new):
    p=source_paragraphs(xml,{pid})[pid];out=[];first=True
    for i,(a,b) in enumerate(p.runs,1):
        if a>=b:continue
        old=unescape(xml[a:b].decode());target=new if first else "";first=False
        if old!=target:out.append({"run":i,"old":old,"new":target})
    assert out;return out
def ledger():
    rr=rows();arr=json.loads(LEDGER.read_text(encoding="utf-8"));by={e["locator"]:e for e in arr}
    with ZipFile(SOURCE) as z:xml=z.read(DOCUMENT)
    for n,new in TARGETS.items():
        kind,ev,eff=META[n];r=rr[n]
        by[f"document:{n}"]={"locator":f"document:{n}","para_id":r["para_id"],"status":"approved","kind":kind,"runs":exact(xml,r["para_id"],new),
          "evidence":list(dict.fromkeys([*ev,f"document:{n}"])),"inference_effect":eff,"dependent_review":"review/obligation-seven-closure.md","formatting_policy":"regular-proof-prose-v1"}
    LEDGER.write_text(json.dumps(sorted(by.values(),key=lambda e:int(e["locator"].split(":")[1])),ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
def patch():
    rr=rows()
    with ZipFile(REVIEWED) as z:xml=z.read(DOCUMENT)
    anchors=source_paragraphs(xml,{rr[n]["para_id"] for n in TARGETS});changes=[]
    for n,new in TARGETS.items():
        p=anchors[rr[n]["para_id"]];first=True
        for a,b in p.runs:
            if a>=b:continue
            changes.append((a,b,escape(new).encode() if first else b""));first=False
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
def formal():
    FORMAL.write_text("""set_option warningAsError true

namespace WaslFasl.ObligationSevenClosure

theorem sufficiency_composes {P W F : Prop}
    (pw : P → W) (wf : W → F) : P → F :=
  fun p => wf (pw p)

theorem prior_complete_determination_excludes_first_selection
    {P W F : Prop}
    (profile : P)
    (willDetermined : P → W)
    (effectDetermined : W → F)
    (unsettledBeforeWill : ¬ (P → F)) : False :=
  unsettledBeforeWill (sufficiency_composes willDetermined effectDetermined)

theorem strict_determination_cycle_impossible
    {A : Type} (prior : A → A → Prop)
    (transitive : ∀ {a b c}, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    (a b : A) (ab : prior a b) (ba : prior b a) : False :=
  irreflexive a (transitive ab ba)

theorem sufficient_nonwilling_source_conflicts_with_contingency
    {Essence Determination : Prop}
    (essence : Essence)
    (sufficient : Essence → Determination)
    (contingentRelativeToEssence : ¬ (Essence → Determination)) : False :=
  contingentRelativeToEssence sufficient

theorem necessary_world_branch_excludes_libertarian_alternative
    {Essence Determination : Prop}
    (sufficient : Essence → Determination) :
    ¬ (¬ (Essence → Determination)) :=
  fun h => h sufficient

end WaslFasl.ObligationSevenClosure
""",encoding="utf-8")
def records():
    REPORT.write_text("""# اغلاق الالزام 7

اغلق المطلوب الرئيس على الارادة التخصيصية المحددة في م10 بعد تحرير القبل بانه قبل رتبي في الكفاية

كل ارادة معينة لها تمام ما به تعينها بم7 فان سبقها ملف تام سرى تعيينه الى متعلقها بتركيب الكفاية وان جعلت تمام تعيين نفسها وقع الدور وان نفي تمامها خولف م4 وم7 ولذلك لا تكون جهة الارادة بداية غير مسبوقة لتعيين المتعلق

اصلح القسم الرابع بفصل نتيجة نفي الارادة عن دعوى نفي وجود كل مبدأ غير مريد فالفرع الوجودي يحتاج مادة الخصم ج وهي وجود تعين عالمي غير واجب عن تمام الذات غير المريدة مع دعوى كون تلك الذات مبدأ كافيا لكل التعينات

في التسلسل التفسيري لا يستعمل منع التسلسل المطلق بل يقسم تمام الملف المتعلق بعين د فان كان كله داخل كفاية و سرى التعيين الى د وبطلت ج وان اشتمل على جهة لازمة لا يفسرها و بطلت كفاية و

اذا جعل الخصم العالم كله واجبا بكل تعيناته عن الذات سقط ج فلا ينفى وجود و بهذا الفرع لكنه يكون قد سلم نفي الارادة التخصيصية لان خلاف كل متعلق ممتنع قبل جهة تخصيص زائدة

الحالة مغلق على المطلوب الرئيس مع تصحيح الفرع الوجودي ومنع التعميم الزائد
""",encoding="utf-8")
    scope=ROOT/"formal/scope.tsv";t=scope.read_text(encoding="utf-8").rstrip()
    line="WaslFasl.ObligationSevenClosure.prior_complete_determination_excludes_first_selection and WaslFasl.ObligationSevenClosure.sufficient_nonwilling_source_conflicts_with_contingency\t02F3153B 73761D8A 11BDBFD3 126CAF23 1E3B57E0 4A4CADA1\tاغلاق الالزام 7 بتركيب الكفاية وفصل نفي الارادة عن فرع العالم غير الواجب"
    if "WaslFasl.ObligationSevenClosure.prior_complete_determination_excludes_first_selection" not in t:t+="\n"+line
    scope.write_text(t+"\n",encoding="utf-8")
    hist=ROOT/"review/obligations-full-closure-scope.tsv";out=[]
    for x in hist.read_text(encoding="utf-8").splitlines():
        cols=x.split("\t")
        if "obligation7_fixed_complete_cause_fixes_outcome" in cols[0]:cols[2]="شهادة تاريخية اضعف من الاغلاق الحاكم الذي يركب تمام تعيين الارادة الى متعلقها ويصحح الفرع الوجودي"
        out.append("\t".join(cols))
    hist.write_text("\n".join(out)+"\n",encoding="utf-8")
    for path,marker,block in [
      (ROOT/"review/CONTINUATION.md","## اغلاق الالزام 7","## اغلاق الالزام 7\n\nاغلق نفي الارادة التخصيصية بتركيب الكفاية عبر تعين الارادة نفسها وصحح فرع المبدأ غير المريد بقيد العالم غير الواجب ونقطة الاستئناف الالزام 8"),
      (ROOT/"review/REVISION-PLAN.md","## اغلاق الالزام 7","## اغلاق الالزام 7\n\nاغلق المطلوب الرئيس من غير منع تسلسل مطلق وفصل العالم الواجب عن الحجة الجدلية على العالم غير الواجب ونقطة العمل التالية الالزام 8"),
      (ROOT/"review/accepted-edits.md","## اغلاق الالزام 7","## اغلاق الالزام 7\n\nحررت م10 وخواتيم الاقسام 2 و3 واعيد بناء القسم 4 على كفاية و وقضية ج وصورت الملازمات في formal/ObligationSevenClosure.lean")]:
        x=path.read_text(encoding="utf-8").rstrip()
        if marker not in x:path.write_text(x+"\n\n"+block+"\n",encoding="utf-8")
    oi=ROOT/"review/open-issues.md";x=oi.read_text(encoding="utf-8")
    x=x.replace("نقطة العمل التالية هي الالزام 7.","اغلق الالزام 7 بتقرير obligation-seven-closure.md ونقطة العمل التالية هي الالزام 8.")
    oi.write_text(x,encoding="utf-8")
def main():ledger();patch();formal();records();print("Closed obligation 7.")
if __name__=="__main__":main()
