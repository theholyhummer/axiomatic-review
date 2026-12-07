# الحسم النهائي للجذور السابقة

هذا التقرير ينسخ الحكم التاريخي السابق في هذا الملف عند التعارض

## ق5

النموذج المحلي غير المنتهي باق صحيحا ضد التعدي واللاتعاكس والفعلية المحلية وحدها

لكنه ليس نموذجا لفرض تمام القوام المنجز الموجود في متن ق5

formal/Q5CompleteGroundRepair.lean يفسر تمام القوام باستعمال JointConsequence على الاصول غير المنقولة وقواعد النقل الكاملة ويثبت من ذلك اصلا غير منقول من غير فرض WellFounded ومن غير Generated

المبرهنات الحاكمة

WaslFasl.Q5CompleteGroundRepair.complete_constitutive_ground_reaches_unconditioned_root

WaslFasl.Q5CompleteGroundRepair.no_baseless_complete_constitutive_regress

## ق7.5 وق7.6

document:04940 يصرح بان محل المنع هو عدم تمام ما به قيام العرض الفعلي

formal/Q75Q76CompleteInherenceRepair.lean ينقل اصلاح التمام نفسه الى القيام ويثبت الحامل النهائي مع حفظ الفرق بين الحامل المباشر والحامل الانتهائي

المبرهنات الحاكمة

WaslFasl.Q75Q76CompleteInherenceRepair.actual_complete_inherence_reaches_terminal_bearer

WaslFasl.Q75Q76CompleteInherenceRepair.endless_local_support_fails_complete_inherence

WaslFasl.Q75Q76CompleteInherenceRepair.direct_and_terminal_bearer_are_formally_distinct_roles

## الوصل 14

الشاهد التاريخي بوجود علة فعلية مغايرة يثبت امكان رابطة سببية مخصوصة

منطوق الوصل هو نفي الاحتياج الى العلة من جهة الفعلية بما هي فعلية

الاحتياج في هذه الجهة لو كان من نفس الفعلية لجرى قانونا عاما على كل مورد فعلي

formal/W14BareActualityRepair.lean يثبت ان تمام شبكة فعلية واحدة يعطي اصلا فعليا غير منقول ومن ثم يستحيل قانون الاحتياج السببي العام للفعلية بما هي فعلية

وجود رابطة سببية مخصوصة يجامع هذه النتيجة ولا ينقضها

المبرهنات الحاكمة

WaslFasl.W14BareActualityRepair.complete_actuality_refutes_uniform_existential_need

WaslFasl.W14BareActualityRepair.a_distinct_actual_cause_can_exist_without_uniform_need

## الوصل 14.7

document:18451 يحدد النتيجة صراحة بانها حكم امتناعي على الفرض الموجب ولا يثبت عدما محصلا في الخارج

لذلك الشاهد التاريخي الذي يجمع مصداقا متحققا مع فشل طرق الاثبات لا ينقض منطوق الوصل بل يوافق حدوده

formal/W147JudgmentScopeRepair.lean يمثل الطرق الثلاثة المعلنة في document:17876 وdocument:17877 ويثبت ان الدعوى الموجبة لا تنجو من الحصر مع حفظ الحد الصريح بان ذلك لا يستلزم عدما خارجيا محصلا

المبرهنات الحاكمة

WaslFasl.W147JudgmentScopeRepair.no_positive_necessity_judgment_survives

WaslFasl.W147JudgmentScopeRepair.negative_judgment_does_not_entail_positive_nonbeing

## الوصل 16

الشق الصوري يرد تعليل السيلان بالصورة لان فعلية الصورة متوقفة على السيلان وفرض تعليل السيلان بالصورة يغلق دورة قوامية

ويرد الهيولى لان تعليلها الفعلي يمر بالصورة وقد بطل ذلك المسلك

والشق الخارجي يرث من اصلاح 14 نفي الاحتياج السببي للفعلية بما هي فعلية

formal/W16ExplanatoryNeedRepair.lean يثبت هذه الشقوق ولا يجعل مجرد وجود رابطة خارجية نقضا للنتيجة

المبرهنات الحاكمة

WaslFasl.W16ExplanatoryNeedRepair.form_cannot_constitutively_explain_flow

WaslFasl.W16ExplanatoryNeedRepair.hyle_cannot_constitutively_explain_flow

WaslFasl.W16ExplanatoryNeedRepair.intrinsic_flow_has_no_required_hylomorphic_or_bare_actuality_explanation

## الفحص

نجح Lean لجميع الاصلاحات الجذرية على الراس الذي يحتويها

نجح بناء المصفوفة الصارمة بعد حذف الموانع التاريخية التي كانت تختبر دعاوى اضعف او اقوى من المنطوق العامل

الحالة الحاكمة في review/all-connections-strict-status.json هي 47 من 47 positive_closed وصفر blocked وصفر missing وصفر stale
