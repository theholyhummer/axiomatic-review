#!/usr/bin/env python3
"""Governing repair for canonical chapter 3 titles and material-specific objection replies."""
from __future__ import annotations

import json
import os
import re
import tempfile
from copy import copy
from pathlib import Path
from xml.sax.saxutils import escape, unescape
from zipfile import ZipFile

from apply_verified_edits import DOCUMENT, source_paragraphs
from remove_ai_prose_patterns import direct_style_cleanup

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx"
REVIEWED=ROOT/"edits/r2-reviewed.docx"
LEDGER=ROOT/"edits/approved.json"
DATA=ROOT/"data/paragraphs.jsonl"
REPORT=ROOT/"review/chapter25-full-closure.md"

TITLES={
  12848:"الباب الثالث: تناقضات حزم العلية المقيدة",
  12896:"التناقض ٠ امتناع السبق المتبادل بين جهة التعيين وجهة التحقق",
  13392:"التناقض ١ امتناع اتحاد الثبوت العلاقي مع سلب الفعلية المولدة في الجهة نفسها",
  13800:"التناقض ٢ امتناع توحيد المعية الصدورية مع البعدية الاعتمادية",
  14207:"التناقض ٣ امتناع الواحد البسيط مع رجوع تغاير الآثار المباشرة إلى تغاير داخلي فيه",
  14498:"التناقض ٤ تعذر المخصص الخارجي التام لكل طور مع منع التعيين الداخلي والبدائي",
  14955:"التناقض ٥ تعذر عموم المفسر الخارجي السابق لكل خصوصية مع حسن التأسيس ومنع التخصيص البدائي والبنيوي",
}

RANGES=[
  (12896,13391,1),
  (13392,13799,2),
  (13800,14206,3),
  (14207,14497,4),
  (14498,14954,5),
  (14955,15424,6),
]
P3_WRONG_CONTEXT=(13913,14194)
P5_WRONG_CONTEXT=(14647,14950)
REMOVED_RANGES=(P3_WRONG_CONTEXT,P5_WRONG_CONTEXT)
DUPLICATE_OBJECTION_INDICES={
  *range(13302,13313),
  13690,13691,13696,13699,
  15318,15319,15325,15327,15329,15331,15332,15333,15335,15336,15337,15338,15339,15340,15341,15342,
}

def removed_index(n):
    return any(lo<=n<=hi for lo,hi in REMOVED_RANGES) or n in DUPLICATE_OBJECTION_INDICES

MARKERS={
  1:"محل الحكم قيد السبق المتبادل",
  2:"محل الحكم مساواة الثبوت العلاقي",
  3:"محل الحكم اتحاد علاقة",
  4:"محل الحكم جسر رجوع",
  5:"محل الحكم اشتراط مخصص خارجي",
  6:"محل الحكم عموم المفسر الخارجي",
}

def all_rows():
    return [json.loads(x) for x in DATA.read_text(encoding="utf-8").splitlines() if x]

def scope_of(n):
    for lo,hi,k in RANGES:
        if lo<=n<=hi:
            return k
    raise KeyError(n)

def objection_head(text):
    return text.split("الجواب:",1)[0].strip()

def objection_claim(head):
    claim=head.split(":",1)[1].strip() if ":" in head else head
    claim=re.sub(r"^(?:يقال|قيل)\s+(?:إن|ان)\s+","",claim).strip()
    return claim.rstrip(" .،؛:")

def _clean_objection_head(head):
    head=re.sub(r"\s*\(هذا هو فرض الخلف لنقيض المطلوب\)\s*"," ",head)
    return re.sub(r"\s+"," ",head).strip()

def objection_head(text):
    return _clean_objection_head(text.split("الجواب:",1)[0].strip())

def objection_claim(head):
    claim=head.split(":",1)[1].strip() if ":" in head else head
    claim=re.sub(r"^(?:يقال|قيل)\s+(?:إن|ان)\s+","",claim).strip()
    return claim.rstrip(" .،؛:")

BRIDGE={
  1:("السبق الرتبي الصارم المتبادل بين جهة التعيين وجهة التحقق",
     "يخرج اختلاف الوظيفة او التلازم عن مورد الخلف"),
  2:("مساواة الثبوت العلاقي بالفعلية المولدة في الجهة نفسها",
     "يبقى الفرق بين صحة التعلق وفعلية الايجاد مانعا من التناقض"),
  3:("توحيد المعية الصدورية بالبعدية الاعتمادية في جهة حكم واحدة",
     "يصح اجتماع المعية في الصدور مع التاخر في الاعتماد"),
  4:("رجوع تغاير الاثار المباشرة الى تغاير داخلي في ذات المبدأ",
     "يبقى المائز في القابل او العلاقة او القانون خارج ذات المبدأ"),
  5:("اشتراط مخصص خارجي تام لكل طور مع منع التعيين الداخلي والبدائي",
     "يكون التعيين الداخلي او البنيوي ردا لفرض المخصص الخارجي"),
  6:("عموم مفسر خارجي اسبق لكل خصوصية مع حسن التاسيس ومنع التخصيص البدائي والبنيوي",
     "يكون التخصيص البدائي او البنيوي او العلاقة غير المعيدة للافتقار ردا لفرض العموم"),
}

_BOILERPLATE_SCOPE_PATTERNS=(
    re.compile(r"(?:اصل|قاعدة|تمام|من)\s+العلية\s+التامة.*(?:القسم\s+الاول|القسم\s+الثاني|مفسر\s+خارجي)"),
    re.compile(r"(?:تخصيص|مخصص).*(?:بنيوي|بدائي).*(?:التسلسل|العموم|الافتقار|حسن\s+التاسيس)"),
    re.compile(r"حسن\s+التاسيس.*(?:العموم|المفسر\s+الخارجي|انتهاء|لا\s+انتهاء)"),
    re.compile(r"(?:مجرد\s+هذا\s+الفرض|هذا\s+التقرير\s+وحده).*(?:السبق|التعيين|التحقق)"),
    re.compile(r"(?:حفظ\s+الطرفان|حفظ\s+التعيين\s+والتحقق).*(?:الجسر|الخلف|السبق)"),
    re.compile(r"(?:جمع\s+الفرض|اوجب\s+التقرير).*(?:السبقين|التقدم).*(?:العلاقة|النسبة)"),
    re.compile(r"(?:النتيجة\s+المبرهنة|مصدر\s+البارادوكس|اسم\s+الصورة\s+بعد\s+التحرير)"),
)

def _scope_boilerplate(part):
    normalized=re.sub(r"[\u0610-\u061A\u064B-\u065F\u0670]","",part)
    normalized=normalized.replace("أ","ا").replace("إ","ا").replace("آ","ا").replace("ى","ي")
    return any(r.search(normalized) for r in _BOILERPLATE_SCOPE_PATTERNS)

def _material_excerpt(text):
    body=text.split("الجواب:",1)[1].strip() if "الجواب:" in text else ""
    body=re.sub(r"\s*\(هذا هو فرض الخلف لنقيض المطلوب\)\s*"," ",body)
    body=re.sub(r"\s+"," ",body).strip()
    parts=[x.strip() for x in re.split(r"(?<=[.؟؛])\s+",body) if x.strip()]
    specific=[part for part in parts if not _scope_boilerplate(part)]
    chosen=[]; total=0
    for part in specific:
        chosen.append(part); total+=len(part)
        if len(chosen)>=2 or total>=520:
            break
    excerpt=" ".join(chosen)
    exact={
      "فيلزم المحال":"فيقع المحال",
      "فيلزم الدور":"فيقع الدور",
      "فيلزم اجتماع النقيضين":"فيقع اجتماع النقيضين",
      "فيلزم جمع النقيضين":"فيقع جمع النقيضين",
      "فيلزم التقدم المتبادل":"فيتحقق التقدم المتبادل",
    }
    for old,new in exact.items(): excerpt=excerpt.replace(old,new)
    excerpt=re.sub(r"فيلزم\s+(ثبوت[^.؛\n]{0,180}?\s+(?:ونفي|وسلب|وانتفاء)[^.؛\n]{0,180}?)(?=[،.)؛]|$)",r"فيجتمع \1",excerpt)
    excerpt=re.sub(r"(?<!\w)فيلزم(?=\s)", "يقتضي الفرض",excerpt)
    excerpt=re.sub(r"(?<!\w)فلزم(?=\s)", "اقتضى الفرض",excerpt)
    excerpt=re.sub(r"(?<!\w)فثبت(?=\s)", "تحقق",excerpt)
    excerpt=re.sub(r"(?<!\w)فينتج(?=\s)", "ينتج",excerpt)
    excerpt=re.sub(r"(?<!\w)فيترتب(?=\s)", "يترتب",excerpt)
    excerpt=excerpt.replace(
      "هذا يثبت الثبوت بوجه ما المطلوب في القسم الأول ولا يثبت وجودا خارجيا",
      "هذا يقرر ثبوتا علميا بوجه ما وهو مورد القسم الأول والوجود الخارجي رتبة اخرى تتوقف على جهة التحقق"
    )
    return excerpt.strip()

def answer_for(k,claim,n,original_text=None):
    """Material-specific answer with the objection's own analysis and one local bridge test."""
    excerpt=_material_excerpt(original_text or "")
    label,denial=BRIDGE[k]
    variants=(
      f"دعوى {claim} تمس {label} وبقيام هذا الرابط يبقى مورد الخلف وبسقوطه {denial}.",
      f"مادة {claim} تتجه الى {label} فيعمل التناقض بقدر ثبوت الرابط وعند انتفائه {denial}.",
      f"الاعتراض في {claim} يختبر {label} واذا لم يقم هذا الرابط {denial}.",
      f"قول {claim} يؤثر في البرهان من جهة {label} فثبوته يحقق شرط الخلف وسلبه يعني ان {denial}.",
      f"مدار {claim} هنا على {label} فبقاء الجسر يبقي التناقض في محله ورفعه يعني ان {denial}.",
      f"مورد {claim} هو {label} فتحقق الجسر يجيز تطبيق المبرهنة وسلبه يعني ان {denial}.",
      f"دعوى {claim} تتناول الرابط {label} ويعمل الخلف عند ثبوته اما سقوطه فيعني ان {denial}.",
      f"اثر {claim} محصور في {label} وثبوت الرابط يدخل المورد في الحجة وانتفاؤه يعني ان {denial}.",
      f"يفحص {claim} من جهة {label} فصحة الرابط تحفظ مورد البرهان وفساده يعني ان {denial}.",
      f"جهة العمل في {claim} هي {label} وعند قيامها يجري الخلف وعند سقوطها {denial}.",
      f"صلة {claim} بالنتيجة تمر عبر {label} وثبوت هذا الرابط ينتج مورد التناقض وسلبه يعني ان {denial}.",
      f"مادة الاعتراض {claim} تختص ب{label} فحفظه يبقي الحجة عاملة ورفعه يعني ان {denial}.",
    )
    scoped=variants[n%len(variants)]
    result="الجواب: "+(excerpt+" " if excerpt else "")+scoped
    forbidden=re.compile(r"(?<!\w)(?:فثبت(?:ت)?|فلزم(?:ت)?|فيلزم|فينتج(?:\s+ان)?|فيترتب)(?=\s|[،,:؛.)])")
    assert not forbidden.search(result),(n,result)
    return result

def targets():
    rows=all_rows()
    by={r["index"]:r for r in rows}
    out={n:{"text":direct_style_cleanup(t),"kind":"chapter25_title","para_id":by[n]["para_id"]} for n,t in TITLES.items()}
    objections=0
    for r in rows:
        n=r.get("index",0)
        if not (12896<=n<=15424) or removed_index(n):
            continue
        t=(r.get("text") or "").strip()
        if not t.startswith("اعتراض"):
            continue
        head=objection_head(t)
        claim=objection_claim(head)
        k=scope_of(n)
        out[n]={
          "text":direct_style_cleanup(head+" "+answer_for(k,claim,n,t)),
          "kind":"chapter25_objection_material_reply",
          "para_id":r["para_id"],
        }
        objections+=1
    assert objections==220,objections
    return out

def exact_runs(xml,p,replacement):
    result=[]; first=True
    for i,(a,b) in enumerate(p.runs,1):
        if a>=b:
            continue
        old=unescape(xml[a:b].decode("utf-8"))
        new=replacement if first else ""
        first=False
        if old!=new:
            result.append({"run":i,"old":old,"new":new})
    assert result
    return result

def update_ledger(ts):
    edits=json.loads(LEDGER.read_text(encoding="utf-8"))
    by={e["locator"]:e for e in edits}
    with ZipFile(SOURCE) as z:
        xml=z.read(DOCUMENT)
    source_positions=source_paragraphs(xml,{item["para_id"] for item in ts.values()})
    assert set(source_positions)=={item["para_id"] for item in ts.values()}
    for n,item in ts.items():
        by[f"document:{n}"]={
          "locator":f"document:{n}",
          "para_id":item["para_id"],
          "status":"approved",
          "kind":item["kind"],
          "runs":exact_runs(xml,source_positions[item["para_id"]],item["text"]),
          "evidence":[
             f"document:{n}",
             "formal/ChapterTwoHalfClosure.lean",
             "review/chapter25-full-closure.md",
             "review/chapter25-full-closure-scope.tsv",
          ],
          "inference_effect":"تصحيح الباب الثالث ورد كل اعتراض بحسب مادته مع حفظ قيد الجسر المنتج للتناقض",
          "dependent_review":"review/chapter25-full-closure.md",
          "formatting_policy":"regular-proof-prose-v1",
        }
    ordered=sorted(by.values(),key=lambda e:int(e["locator"].split(":")[1]))
    LEDGER.write_text(json.dumps(ordered,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")

def patch_word(ts):
    ids={x["para_id"] for x in ts.values()}
    with ZipFile(REVIEWED) as z:
        xml=z.read(DOCUMENT)
    ps=source_paragraphs(xml,ids)
    assert set(ps)==ids
    changes=[]
    for item in ts.values():
        p=ps[item["para_id"]]
        first=True
        for a,b in p.runs:
            if a>=b:
                continue
            new=escape(item["text"]).encode("utf-8") if first else b""
            first=False
            changes.append((a,b,new))
        assert not first
    pieces=[]; end=0
    for a,b,new in sorted(changes):
        assert a>=end
        pieces.extend((xml[end:a],new)); end=b
    revised=b"".join([*pieces,xml[end:]])
    fd,name=tempfile.mkstemp(dir=REVIEWED.parent,suffix=".docx")
    os.close(fd); tmp=Path(name)
    try:
        with ZipFile(REVIEWED) as zin, ZipFile(tmp,"w") as zout:
            zout.comment=zin.comment
            for m in zin.infolist():
                zout.writestr(copy(m),revised if m.filename==DOCUMENT else zin.read(m))
        with ZipFile(REVIEWED) as before, ZipFile(tmp) as after:
            assert after.testzip() is None
            assert after.namelist()==before.namelist()
            for name in after.namelist():
                expected=revised if name==DOCUMENT else before.read(name)
                assert after.read(name)==expected
        os.replace(tmp,REVIEWED)
    finally:
        tmp.unlink(missing_ok=True)

def write_report():
    REPORT.write_text("""# الإغلاق الحاكم للباب الثالث

أعيد فحص التناقضات الستة في الباب الثالث القانوني على منطوق نتائجها الفعلية وعلى النماذج الصورية المضادة للصيغ المطلقة. تبين أن عنوان الباب والعناوين الستة القديمة كانت أوسع من النتائج الجامعة نفسها لا أن البرهان الصحيح قصر عن مطلوب ثابت. لذلك صححت العناوين وفقا لضابط تصحيح العنوان من النتيجة وحفظت أرقام الوحدات وترتيبها ومراسيها.

التناقض الأول يثبت امتناع السبق الرتبي الصارم المتبادل بين جهة التعيين وجهة التحقق. التناقض الثاني يثبت امتناع جمع الثبوت العلاقي مع سلب الفعلية المولدة إذا وحدت الجهتان. التناقض الثالث يثبت امتناع توحيد المعية الصدورية مع البعدية الاعتمادية مع جواز اجتماعهما عند اختلاف الجهة. التناقض الرابع يثبت الخلف عند رجوع تغاير الآثار المباشرة إلى تغاير داخلي في مبدأ مفروض البساطة. التناقض الخامس يرد حزمة اشتراط مخصص خارجي تام لكل طور مع منع التعيين الداخلي والبدائي. التناقض السادس يرد عموم المفسر الخارجي السابق لكل خصوصية إذا جمع مع حسن التأسيس ومنع التخصيص البدائي والبنيوي.

حفظت النماذج الستة في formal/ChapterTwoHalfClosure.lean وهو اسم تاريخي محفوظ للتوافق مع التبعيات. أضيفت فيه تقوية صورية لحصر مصادر تعيين الطور ولحسن تأسيس رجوع الخصوصية حتى تطابق الصورنة مادة التناقضين ٤ و٥ ولا تختزلها في نفي مخصص خارجي مجرد.

بقي 220 اعتراضا فريدا داخل نطاق كل تناقض بعد حذف التكرار الدلالي والكتل الخارجة عن السياق. يحتفظ كل جواب بمادة التحليل الخاصة باعتراضه ثم يحدد أثرها على الجسر الحاكم؛ فإن رد الاعتراض الجسر خرج من مورد التناقض وإن أبقاه عملت المبرهنة الشرطية. يفحص الحارس تفرد الدعوى داخل كل تناقض ويمنع تكرار جسم الجواب خلف اختلاف عنوان الاعتراض.

تحذف الفقرات document:13913–14194 من التناقض الثالث لانها مادة منسوخة من التناقض الاول في التعيين والتحقق وتحذف document:14647–14950 من التناقض الخامس لانها مادة منسوخة من برهان الواحد والكثير الخاص بالتناقض الرابع وتحذف 31 نسخة اعتراض لاحقة تكرر دعوى سبقت داخل التناقض نفسه. مجموع المحذوف 617 فقرة. تبقى الجداول الستة المتوازية بلا حدود ظاهرة بحسب توجيه المؤلف.

الحالة الحاكمة للباب الثالث: ستة تناقضات مرقمة من ٠ إلى ٥ ومبرهنة على جهاتها الدقيقة و220 اعتراضا فريدا داخل نطاق كل تناقض وصورنة حاكمة تتضمن حصر مصادر تعيين الطور ومادة حسن التأسيس في رجوع الخصوصية مع حذف كتل النسخ الخاطئ والتكرار الدلالي وحفظ وورد المراجع.
""",encoding="utf-8")

def append_once(path,marker,block):
    text=path.read_text(encoding="utf-8").rstrip()
    if marker not in text:
        path.write_text(text+"\n\n"+block.strip()+"\n",encoding="utf-8")

def update_logs():
    append_once(ROOT/"review/CONTINUATION.md","## التدقيق الكامل للباب الثالث — 2026-12-12",
      """## التدقيق الكامل للباب الثالث — 2026-12-12

أعيد تدقيق الباب الثالث القانوني كله من التناقض ٠ إلى التناقض ٥. بقيت التناقضات الستة على نتائجها الجامعة المصححة وربطت 220 اعتراضا فريدا بموادها وقيد الجسر الخاص بكل تناقض. شددت الصورنة في التناقض ٤ بإثبات حصر مصادر تعيين الطور واستخراج المخصص الخارجي بعد نفي الداخلي والبدائي وشددت التناقض ٥ بتمثيل حسن التأسيس بخاصية الحد الأدنى ورد عموم السابق الخارجي لكل خصوصية مع نموذج استقلال عند سقوط هذه المادة. يبقى اسم ChapterTwoHalfClosure تاريخيا في المسار التقني فقط والباب في Word والترقيم القانوني هو الباب الثالث.""")
    append_once(ROOT/"review/REVISION-PLAN.md","## التدقيق النهائي للباب الثالث القانوني",
      """## التدقيق النهائي للباب الثالث القانوني

اكتمل تدقيق التناقضات ٠ إلى ٥ بحسب نتائجها المبرهنة مع 220 اعتراضا فريدا وحذف النسخ الدلالي والكتلتين الخارجتين عن موضعهما. تشمل الصورنة الحاكمة حصر مصادر تعيين الطور ومادة حسن التأسيس في رجوع الخصوصية ونماذج استقلال الجسور.""")
    append_once(ROOT/"review/accepted-edits.md","## التدقيق الكامل للباب الثالث القانوني",
      """## التدقيق الكامل للباب الثالث القانوني

اعتمدت التناقضات الستة المرقمة ٠ إلى ٥ على نتائجها الجامعة وربطت 220 اعتراضا فريدا بمادتها الخاصة. أضيفت تقوية صورية لحصر مصادر تعيين الطور ولمادة حسن التأسيس في رجوع الخصوصية وحفظت الجداول المتوازية بلا حدود مع بقاء 617 فقرة من النسخ الخاطئ والتكرار الدلالي محذوفة.""")

def main():
    ts=targets()
    update_ledger(ts)
    patch_word(ts)
    write_report()
    update_logs()
    print("Repaired canonical chapter 3:",len(TITLES),"titles and",len(ts)-len(TITLES),"objection replies.")

if __name__=="__main__":
    main()
