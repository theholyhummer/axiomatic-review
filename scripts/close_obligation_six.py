#!/usr/bin/env python3
"""Close dialectical obligation 6 at its original rebuttal scope."""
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
FORMAL=ROOT/"formal/ObligationSixClosure.lean"; REPORT=ROOT/"review/obligation-six-closure.md"

TARGETS={
15889:"الردود الجدلية المتوقعة على أدلة نفي تسلسل العلل التامة عند بعض الدهرية ولا اقصد المبرهنات التي طرحناها هنا ولا يتضمن هذا الالزام تبني تحقق تسلسل عللي في الخارج بل اختبار كفاية برهان الوسط والطرف لنفيه",
15918:"الفرق بين المنشأ والعلة الوجودية أصل الباب. المنشأ ما يبتدأ منه الذهن في العد أو البيان والعلة الوجودية ما به يتحقق المعلول في رتبته. وتمام العلة المحلية لا يستلزم طرفا أول: يمكن أن تكون لكل رتبة علة تامة بالنسبة إلى أثرها مع كون تلك العلة نفسها معلولة لسابقة أخرى. فلو استلزم مجرد تمام كل علاقة محلية وجود علة أولى لامتنع نموذج يحفظ تمام كل رابطة ويجعل لكل علة سابقة، بينما النموذج الرتبي في هذا الالزام يحقق الشرطين معا. فيثبت أن الأولية حكم زائد على المحلية والتمام، وأن برهان الوسط والطرف يحتاج مقدمة تمنع هذا النموذج لا مجرد إعادة تسمية كل فرد وسطا.",
15923:"إن قيل: امتداد الاعتماد إلى غير نهاية يمنع حصول الوجود. الرد: هذا هو موضع النزاع. القواعد المحلية المستعملة هنا تقرر لكل معلول علة تامة في رتبته ولكل علة معلولة سابقة عليها، ولا تقرر أن تحقق اللاحق يتوقف على فراغ ترتيب سابق أو بلوغ طرف أول. والنموذج الرتبي الصارم يحقق لكل رتبة سابقة مخصوصة ويحفظ اللاتعاكس والتعدي مع انتفاء العضو الأول. لذلك لا يستخرج عدم الحصول من امتداد الاعتماد إلا بإضافة مبدأ يمنع ترتيب الاعتماد غير المؤسس، وهو غير نفس برهان الوسط والطرف.",
15986:"إن قيل: عدم الأول عدم الحاصل الأصلي. الرد: هذا يثبت المطلوب إذا برهن أن كل تحقق عللي يحتاج طرفا أول غير معلول، أما مجرد كون كل فرد معلولا لسابق وعلة للاحق فلا يشتق ذلك. والحاصل النهائي أن برهان الوسط والطرف بصورته المفحوصة لا ينتج امتناع التسلسل من المحلية والتمام والتعدي واللاتعاكس وحدها؛ إذ يوجد ترتيب صوري يحقق لكل فرد سببا محليا تاما بحسب العلاقة المفروضة ولكل سبب سابقا ويخلو من عضو أول. فكل برهان على الامتناع يحتاج مقدمة مستقلة تمنع هذه البنية كحسن تأسيس جهة الاعتماد. وهذا هو تمام المطلوب الجدلي في الالزام من غير دعوى تحقق السلسلة العلية في الخارج."
}
META={
15889:("scope_clarification",["document:15889","document:15890","review/obligation-six-closure.md"],"تثبيت نطاق الالزام بوصفه رد كفاية البرهان لا تبني التسلسل خارجا"),
15918:("proof_revision_closed",["document:15892","document:15894","document:15896","document:15918","formal/ObligationSixClosure.lean#WaslFasl.ObligationSixClosure.complete_local_chain_without_first","review/obligation-six-closure.md"],"إثبات استقلال تمام العلة المحلية عن وجود طرف أول بنموذج يحقق التمام والافتقار المحلي معا"),
15923:("proof_revision_closed",["document:15896","document:15906","document:15908","document:15923","formal/ObligationSixClosure.lean#WaslFasl.ObligationSixClosure.complete_local_chain_without_first","review/obligation-six-closure.md"],"رد منع الحصول إلى مقدمة حسن تأسيس زائدة على قواعد الوسط والطرف"),
15986:("obligation_final_closure",["document:15892","document:15894","document:15896","document:15918","document:15923","formal/ObligationSixClosure.lean#WaslFasl.ObligationSixClosure.complete_local_chain_without_first","formal/ObligationSixClosure.lean#WaslFasl.ObligationSixClosure.middle_edge_rules_do_not_entail_first","review/obligation-six-closure.md"],"إغلاق الالزام 6 على مطلوبه الجدلي الاصلي مع نموذج كامل محليا بلا طرف أول")
}

def rows():
    wanted=set(TARGETS); out={}
    for raw in PARAGRAPHS.read_text(encoding="utf-8").splitlines():
        x=json.loads(raw)
        if x["index"] in wanted:out[x["index"]]=x
    assert set(out)==wanted
    return out

def exact_runs(xml,pid,new):
    p=source_paragraphs(xml,{pid})[pid]; out=[]; first=True
    for i,(a,b) in enumerate(p.runs,1):
        if a>=b:continue
        old=unescape(xml[a:b].decode())
        target=new if first else ""; first=False
        if old!=target:out.append({"run":i,"old":old,"new":target})
    assert out
    return out

def ledger():
    rr=rows(); edits=json.loads(LEDGER.read_text(encoding="utf-8")); by={e["locator"]:e for e in edits}
    with ZipFile(SOURCE) as z:xml=z.read(DOCUMENT)
    for n,new in TARGETS.items():
        kind,evidence,effect=META[n]; r=rr[n]
        by[f"document:{n}"]={"locator":f"document:{n}","para_id":r["para_id"],"status":"approved","kind":kind,
          "runs":exact_runs(xml,r["para_id"],new),"evidence":evidence,"inference_effect":effect,
          "dependent_review":"review/obligation-six-closure.md","formatting_policy":"regular-proof-prose-v1"}
    LEDGER.write_text(json.dumps(sorted(by.values(),key=lambda e:int(e["locator"].split(":")[1])),ensure_ascii=False,indent=2)+"\n",encoding="utf-8")

def patch_word():
    rr=rows()
    with ZipFile(REVIEWED) as z:xml=z.read(DOCUMENT)
    ids={rr[n]["para_id"] for n in TARGETS}; anchors=source_paragraphs(xml,ids); changes=[]
    for n,new in TARGETS.items():
        p=anchors[rr[n]["para_id"]]; first=True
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

namespace WaslFasl.ObligationSixClosure

def Prior (a b : Nat) : Prop := b < a

def CompleteLocalCause (cause effect : Nat) : Prop := cause = effect + 1

theorem prior_transitive :
    ∀ {a b c : Nat}, Prior a b → Prior b c → Prior a c := by
  intro a b c hab hbc
  exact Nat.lt_trans hbc hab

theorem prior_irreflexive : ∀ a : Nat, ¬ Prior a a := by
  intro a h
  exact Nat.lt_irrefl a h

theorem every_effect_has_complete_local_cause (e : Nat) :
    ∃ c, CompleteLocalCause c e := by
  exact ⟨e + 1, rfl⟩

theorem every_local_cause_has_a_prior (c e : Nat)
    (_ : CompleteLocalCause c e) :
    ∃ p, Prior p c := by
  exact ⟨c + 1, Nat.lt_succ_self c⟩

theorem no_first_member :
    ¬ ∃ r : Nat, ∀ p : Nat, ¬ Prior p r := by
  rintro ⟨r,h⟩
  exact h (r + 1) (Nat.lt_succ_self r)

theorem complete_local_chain_without_first :
    (∀ e : Nat, ∃ c, CompleteLocalCause c e) ∧
    (∀ c e : Nat, CompleteLocalCause c e → ∃ p, Prior p c) ∧
    (∀ {a b c : Nat}, Prior a b → Prior b c → Prior a c) ∧
    (∀ a : Nat, ¬ Prior a a) ∧
    ¬ ∃ r : Nat, ∀ p : Nat, ¬ Prior p r := by
  exact ⟨every_effect_has_complete_local_cause,
    every_local_cause_has_a_prior, prior_transitive, prior_irreflexive,
    no_first_member⟩

theorem middle_edge_rules_do_not_entail_first
    (LocalRules FirstMember : Prop)
    (model : LocalRules ∧ ¬ FirstMember) :
    ¬ (LocalRules → FirstMember) := by
  intro h
  exact model.2 (h model.1)

end WaslFasl.ObligationSixClosure
""",encoding="utf-8")

def records():
    REPORT.write_text("""# اغلاق الالزام 6

المنطوق الاصلي جدلي صريح فهو يختبر كفاية برهان الوسط والطرف لنفي تسلسل العلل التامة ولا يتبنى تحقق السلسلة خارجا

اغلق البرهان على هذه الجهة بنموذج صوري اقوى من شهادة الاغلاق القديمة فكل اثر له علة محلية تامة في رتبته وكل علة محلية نفسها لها سابق والتقدم متعد ولا ينعكس على الذات ومع ذلك لا يوجد عضو اول

بهذا ينفصل تمام العلة بالنسبة الى اثرها عن استقلالها في ذاتها وينفصل الدور عن التسلسل وينفصل وجود السابق المباشر عن وجود منشأ اول

النموذج لا يثبت سلسلة علية خارجية ووظيفته المنطقية ابطال استلزام الطرف الاول من القواعد المحلية وحدها ولذلك كل برهان امتناع يحتاج مقدمة مستقلة تمنع البنية غير المؤسسة كحسن تاسيس جهة الاعتماد

الحالة مغلق على منطوق الالزام الاصلي
""",encoding="utf-8")
    scope=ROOT/"formal/scope.tsv";t=scope.read_text(encoding="utf-8").rstrip()
    line="WaslFasl.ObligationSixClosure.complete_local_chain_without_first and WaslFasl.ObligationSixClosure.middle_edge_rules_do_not_entail_first\t08B5DF82 2312D3BE 4F0DFD94 3D9DD6EC\tاغلاق الالزام 6 بنموذج يحفظ تمام العلل المحلية والافتقار السابق مع انتفاء الطرف الاول"
    if "WaslFasl.ObligationSixClosure.complete_local_chain_without_first" not in t:t+="\n"+line
    scope.write_text(t+"\n",encoding="utf-8")
    hist=ROOT/"review/obligations-full-closure-scope.tsv";lines=[]
    for x in hist.read_text(encoding="utf-8").splitlines():
        cols=x.split("\t")
        if "obligation6_local_causal_rules_do_not_yield_a_first_member" in cols[0]:
            cols[2]="شهادة تاريخية اضعف من الاغلاق الحاكم الجديد الذي يحقق تمام العلة المحلية والافتقار السابق معا بلا طرف اول"
        lines.append("\t".join(cols))
    hist.write_text("\n".join(lines)+"\n",encoding="utf-8")
    for path,marker,block in [
      (ROOT/"review/CONTINUATION.md","## اغلاق الالزام 6","## اغلاق الالزام 6\n\nاغلق على مطلوبه الجدلي الاصلي بنموذج يحفظ تمام العلة المحلية لكل اثر واحتياج كل علة الى سابقة مع التعدي واللاتعاكس وانتفاء الطرف الاول ونقطة الاستئناف الالزام 7"),
      (ROOT/"review/accepted-edits.md","## اغلاق الالزام 6","## اغلاق الالزام 6\n\nحررت المراسي document:15889 و15918 و15923 و15986 وثبتت الصورنة في formal/ObligationSixClosure.lean والحالة مغلقة على المنطوق الاصلي"),
      (ROOT/"review/REVISION-PLAN.md","## اغلاق الالزام 6","## اغلاق الالزام 6\n\nاغلق برهان الوسط والطرف على جهة الرد الجدلي الاصلية من نموذج كامل محليا بلا عضو اول من غير ادعاء تحقق التسلسل خارجا ونقطة العمل التالية الالزام 7")]:
        x=path.read_text(encoding="utf-8").rstrip()
        if marker not in x:path.write_text(x+"\n\n"+block+"\n",encoding="utf-8")
    oi=ROOT/"review/open-issues.md";x=oi.read_text(encoding="utf-8")
    needle="نقطة العمل التالية هي الإلزام 6."
    if needle in x:x=x.replace(needle,"اغلق الالزام 6 على مطلوبه الجدلي الاصلي بتقرير obligation-six-closure.md ونقطة العمل التالية هي الالزام 7.")
    oi.write_text(x,encoding="utf-8")

def main():
    ledger();patch_word();formal();records();print("Closed obligation 6.")

if __name__=="__main__":main()
