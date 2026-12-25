# Reproducible Arabic prose checks
The models run offline after downloading their public weights. The manuscript is never transmitted to third-party services. Both exact model revisions and safetensors SHA256 hashes are enforced by download_models.py and run_arabic_detector_recovery.py. No remote-code execution is enabled.

From scripts/arabic-prose-review:
```sh
export UV_CACHE_DIR="$PWD/detector-runtime/.uv-cache"
uv venv detector-runtime/.venv
uv pip install --python detector-runtime/.venv/bin/python --index-url https://download.pytorch.org/whl/cpu 'torch==2.7.1'
uv pip install --python detector-runtime/.venv/bin/python 'transformers==4.53.3' 'sentencepiece==0.2.3'
python detector-runtime/download_models.py
detector-runtime/.venv/bin/python run_arabic_detector_recovery.py --current current.docx --base previous.docx --start 5502E895 --end 40BC3025 --output review-intro-models.json
```
For a full chapter, select its actual native first paragraph and the next chapter's first paragraph. Reuse only exact matching text hashes and pinned model revisions via --reuse, after verifying the previous report. Both classifiers are fallible, especially on short paragraphs, classical philosophical Arabic, and polished text. Their evidence assists exact independent prose review, never a proof of authorship or a reason to narrow or change a philosophical claim. Do not commit large model weights or virtual environments to GitHub. Keep the setup script, model revisions, hashes, runner, and result ledgers in version control at publication.
