# W14–16 scoped native candidate recovery

This is a candidate for coordinated merge, not a final or author-approved manuscript. Do not replace main or the authorized Word file with this isolated scope.

Required inputs:
- Base `recovery/r2-reviewed.docx` SHA256 `38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4`.
- Copy the 13 files under `final-patch-ledger/` from this branch to `colleague-w14-16/final-patch-ledger/` (they contain all 621 exact before/after texts and hashes).
- Copy `apply-final-ledger-from-base.py`, `native-review-candidate-621.json`, `native-insertion-ledger.json`, `native-insertion-model-reviewed-88.json`, `insert-verified-signals.py`, `repair-native-fitch-scope.py`, `native-final-body-anchors.txt` into `colleague-w14-16/`.
- Copy repository `scripts/continuous_fitch.py` version blob `8b74fc07f52362f2182856f60a24ae5f807f0b49` into `colleague-w14-16/continuous_fitch.py`. Uses lxml.

From the workspace root:

```sh
python colleague-w14-16/apply-final-ledger-from-base.py colleague-w14-16/native-review-candidate-621.json
sha256sum colleague-w14-16/w14-16-native-existing-pilot.docx
# a5241741204d8806156fb3fbc88c73e8a69c830184d20f08db56d155ded583f5
python colleague-w14-16/insert-verified-signals.py colleague-w14-16/w14-16-native-existing-pilot.docx colleague-w14-16/native-insertion-model-reviewed-88.json
sha256sum colleague-w14-16/w14-16-native-insertion-pilot.docx
# 7fb08d7add190ed046631bcded17b31e88fcd8f2351d0e09652ca7a28e5ded22
python colleague-w14-16/repair-native-fitch-scope.py
sha256sum colleague-w14-16/w14-16-native-fitch-candidate.docx
# 11870f5deb04045e557fc0d755cf37e7fcd5e88a65f2185799a2d3db2ecc9a4b
```

Exact existing-only reconstruction was independently rerun and reproduced the first SHA. The second and third hashes were independently produced by the guarded scripts. The Word candidate retains all outside-scope text/native parts; first stage byte-exact inverse of document XML, second and third canonical exact outside untouched body nodes and native notes, all other ZIP parts byte-identical. No source/footer/header/styles replaced. Every original 685 paragraph accounted for: 612 rewritten, 9 heading corrections, 64 original headings/locators retained; 81 new paragraphs (75 substantive/structural original plus 6 explicit headings) and 7 native footnotes. All 26 colleague-only paragraphs considered, replaced by the three scoped signals where appropriate. Native Fitch repairs: 9 blocks, 68 unchanged proof texts, 12 new rails; 0 explicit hypothesis-marker opening mismatch, 10 justified implicit openings. No remaining geometry hold in the 621 replacements. Every one of the 766 body texts and seven native footnote texts matches the diagnostic SHA. There are 21 checked axiom-free Lean theorems in `W14_16Scoped-checked.lean` with real local log; this is not formal validation of every philosophical sentence. Actual full pagination/rendering and broader manuscript dependency/claim verification/merge approval remain pending. Do not describe this candidate as final merely from model or structural checks.

Model evidence: complete raw initial model chunks (`model-evidence/model-farras-chunk000–015.json` and `model-arabert-chunk000–015.json`), plus `model-final5-*-delta.json` and final coverage maps. Delta carries 75 exact new or changed diagnostic rows per model and 1490 unchanged diagnostic rows by id/side/text SHA, 1565 total each. Native candidate body actual 766 IDs and 1387 versions per model (621 old +766 current), no truncation or excluded items; all seven footnote text hashes match diagnostic rows. The remaining diagnostic versions are drafting stages, old colleague-only text or footnotes. See `actual-native-model-evidence.json` and `native-fitch-audit-after-repair-summary.json`. High-score contextual rereads 451 across original scopes, not a detector authorship guarantee.
