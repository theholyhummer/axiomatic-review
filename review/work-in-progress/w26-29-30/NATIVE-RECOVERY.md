# Native W26/29/30 recovery (not accepted or published)
Base: `root-no-deferral/broad-native-pilot.docx` SHA256 7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018.
Restore each base64 archive with `base64 -d native-recovery-part0N.tar.gz.b64 > native-recovery-part0N.tar.gz`, check SHA256 and extract all into `doctrine-native-w26-29-30/` (not repo main). Each archive contains plain JSON ledgers, source locks, actual patches and scripts.
|archive|SHA256|commit (download at this or later ref)|
|---|---|---|
|01|360cddd2d32ff956fb5d71b02faf18981c49d427028c0b57578e1a66138ccab8|72bff3e5bf128ec9389a812a1b85aacd904340bf|
|02|e3376f40197a59f647b9b9ef5a1d10ef884a575a67f3af88392265cd468abce7|e13d6a39f0c7270e900fca69fc9d501d74603f49|
|03|4c278700287aa2afbbb08dec2f3b7ca456125ed2575076e76aedb02899fa407e|ecf8888ad6d66a4229242d400e47f5669d678b9b|
|04|dca8ed607baf888c79fbbe8cc60aeed36d017206e62cc33be7f98fda3c40cb28|042d1c2afdd030c61054cc43fd7bac98ba218637|

Run apply-isolated.py w26, w29, w30 sequentially from workspace root with exact base and external sources (paths and hashes in external.json). Then run supplement.py. The candidate staged Word SHA256 sequence is:
- w26-pilot.docx b35319a127be51ef27aa6e3185c5e0d35c78c067930438d7afda4435cd898157
- w29-pilot.docx 4947d1742ca177053c57da2d83ae10ca121c15642c3589e12982d0ee185f73ed
- w30-pilot.docx c0343389f0e8971d1ebd72fcf3909087196e43f0bff6c4c17e29dc89aeb3e4b0
- cumulative-selected-pilot.docx 5539c07bef4ca4cb660ee117b64f9476b34eaacd50cebbd89ec69911f1cefdf8

Exact patch byte ranges contain both old and new source XML and hashes. To recover without rerunning source checks, replace each old span by exact new bytes in sequence, requiring every old span hash, then verify target XML hash, preserve all other package parts. Each inverse was tested. 147 W26, 128 W29, 166 W30 text replacements, 1 proven duplicate deletion at 4FCAA4F7. 3+39 unresolved semantic/source holds left unchanged, including original W29 claims on numerical partition/substance. Aristotle footnote reference 177 preserved in its exact native run and source role. 441 exact old/new pairs in miniature docx + manifest. Model/Fitch final checks pending; no final acceptance. Initial diagnostic locates pre-existing plain-text proof steps, 177 native Fitch rows and 10 opening flags.
