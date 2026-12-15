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
