# Arabic AI model audit

`scripts/audit_arabic_ai_models.py` is a read-only triage pass for the reviewed Word manuscript. It never rewrites the DOCX and it excludes protected formal material from model windows before inference.

The default ensemble uses two free local Hugging Face classifiers:

- `Rashidbm/farras-xlmr-arabic-ai-detector` with AI label index 1
- `nawaf11570/arabic-ai-arabert` with AI label index 1

The script groups only consecutive unprotected prose into overlapping windows and maps each model score back to the Word paragraph IDs and source locators. A paragraph becomes a review candidate only when both default models exceed the configured threshold on its covering windows. Tables Word math project source locks formal openings formal symbols and dense proof anchors are conservatively marked protected and never enter a model window.

Run a structural inventory without downloading models:

```bash
python3 scripts/audit_arabic_ai_models.py edits/r2-reviewed.docx \
  --report /tmp/arabic-ai-audit.json --no-models
```

Run the two-model audit locally after installing CPU PyTorch and Transformers:

```bash
python3 scripts/audit_arabic_ai_models.py edits/r2-reviewed.docx \
  --report /tmp/arabic-ai-audit.json --threshold 0.75
```

The manual GitHub Actions workflow `.github/workflows/audit-arabic-ai-models.yml` runs the same read-only audit and uploads `report.json` as an artifact. It does not commit generated scores into the repository.

The report is an editorial triage instrument. Model probability is not authorship proof and should not cause automatic rewriting. Any later prose revision should preserve the repository's proof scope references anchors and source locks.


## Authorial before-after iteration

For prose revision use `.github/workflows/authorial-prose-iteration.yml` rather than the regex prose gate.

The workflow performs one closed iteration:

1. run the two real local classifiers on the source DOCX
2. validate paraId-anchored proposed rewrites with `scripts/check_authorial_semantic_lock.py`
3. apply accepted patches only to a temporary DOCX with `scripts/apply_authorial_iteration.py`
4. run the same two classifiers again on the temporary DOCX
5. compare each changed paragraph and its covering windows with `scripts/compare_authorial_ai_audits.py`
6. reject the iteration if the semantic lock fails if the ensemble does not improve by the requested margin or if either detector materially regresses
7. upload the candidate DOCX and all reports as artifacts without replacing the reviewed source

The governing writing policy is `review/AUTHORIAL-VOICE.md`. The terminology lock is `review/authorial-terminology-lock.json`.

A patch file contains a `records` array. Each record is anchored by `para_id` and carries the exact current `old` text the proposed `new` text and a `genre` such as `main` `introduction` `signal` or `proof`. Main proof and definition prose promote scope-marker changes to semantic failures. Project source locks remain protected unless a separate proof task explicitly authorizes them.

The model audit is statistical triage and the semantic gate has higher authority. A detector improvement can never license a change in proof force terminology reference scope quantification negation or dependency direction.
