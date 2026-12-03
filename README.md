# مراجعة الوصل والفصل

حالة العمل هي فهرسة نصية شاملة للنسخة المرفقة ومراجعة دلالية جزئية مع اصلاحات محققة موضعيا وسجل لاستكمال الملازمات والاعتراضات الباقية. ارقام الفقرات `document:NNNNN` معرفات ثابتة نسبة الى اصل وورد. ارقام الصفحات من الفهرس المحفوظ قبل المراجعة. تضم النسخة وصولا وتمهيدا بعد اخر مدخل في الفهرس المطبوع.

| الملف | المحتوى |
| --- | --- |
| `review/CONTINUATION.md` | نقطة البدء في محادثة جديدة وحدود العمل المنجز وسجل ما بقي |
| `review/REVISION-PLAN.md` | خطة إصلاح جميع نطاقات الكتاب وترتيب التحقّق منها |
| `review/preliminaries.md` | مراجعة باب القبليات من المدخل إلى قبلي ٣ وسجلّ براهينه وتبعياته |
| `review/proposition-23.md` | تحرير اقسام القضية 23 ومقادير التحقق وسجل المطالب العامة |
| `review/foundational-review.md` | تحرير المواضع التاسيسية والواقعية والرتبة والحس والمنطق مع دفاترها التفصيلية |
| `review/foundational-edits.tsv` و`review/foundational-dependencies.tsv` و`review/foundational-verification.json` | مراسي التحرير وتبعياته ومطابقة المطالب ونسخة وورد |
| `review/q23-coverage.tsv` و`review/q23-dependencies.tsv` و`review/q23-verification.json` | جرد نطاق القضية وتبعياتها وفحوص نسخة وورد |
| `source/r2.docx` | الاصل المحفوظ في Git عند الوسم `original` مع بصمة في `source/SHA256SUMS` |
| `edits/r2-reviewed.docx` | نسخة وورد بتعديلات هذه المرحلة |
| `edits/approved.json` | اللفظ السابق واللاحق وبينة كل تعديل ومحل فحص اثره |
| `data/SCHEMA.md` | بيان الفقرات والجداول والصيغ والعناوين ووحدات الاستدلال |
| `data/dependencies/README.md` | طريقة قراءة شبكة الاحالات واسترجاع التبعيات ودرجات تعيينها |
| `review/accepted-edits.md` | تعليل التعديلات المطبقة وحدود التصحيح |
| `review/opening.md` و`review/middle.md` و`review/ending.md` | المراجعة البرهانية الموضعية ودفاتر نطاق التغطية |
| `review/proof-steps.tsv` | جرد خطوات الاصل مع اشارات الخلف والحصر وحالة تعيين الاحالات لكل فقرة |
| `review/scope-inventory.tsv` | جرد الوحدات بحسب النطاق وعدد العلامات النصية المصنفة |
| `formal/BookProofs.lean` | ملف Lean الواحد للبراهين والنماذج المحوّلة، وتضاف إليه الصور الجديدة |
| `formal/scope.tsv` و`formal/verification.txt` | مصادر الصورنة وخرج التحقق في Lean 4 |

شبكة الاعتماد تسجل الاحالات النصية وقوة تعيين عناوينها. صحة كل ملازمة والتبعيات الضمنية تحتاج مقابلة الدليل ومقدماته. دفتر كل قسم يعين المواضع التي شملها الفحص الدلالي. بيانات الجرد تقيد كل صيغة وعلامة في نطاقها وقد تجتمع علامات متعددة في فقرة واحدة. لا تحمل القضايا المفتوحة في تقارير المراجعة رتبة النتائج المحققة بمجرد ورودها في الشبكة.

## اعادة الفحص

```sh
sha256sum -c source/SHA256SUMS
python scripts/check_corpus.py source/r2.docx data
python scripts/compile_review_ledger.py .
sh formal/check.sh
```

يستعمل فحص الفهرس `lxml` ويعين `formal/lean-toolchain` اصدار Lean. يمكن تعيين ملف التنفيذ بمتغير `LEAN_BIN`. لاستعادة نسخة وورد المعدلة من سجل التعديلات يستعمل الامر التالي مع بصمة الاصل المثبتة في سجل التحقق.

```sh
python scripts/apply_verified_edits.py source/r2.docx edits/approved.json edits/r2-reviewed.docx --sha256 326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02
```
