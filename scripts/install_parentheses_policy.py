#!/usr/bin/env python3
"""Install the verified RTL formatting into future full and anchored rebuilds."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
p=root/'scripts/apply_verified_edits.py'
s=p.read_text()
old='    return edited\n\n\ndef main():'
new='    from normalize_arabic_parentheses import transform\n    return transform(edited)\n\n\ndef main():'
assert old in s
s=s.replace(old,new,1)
old='            os.replace(staging_path, options.output)'
new='            from normalize_arabic_parentheses import patch as patch_parentheses\n            patch_parentheses(staging_path)\n            os.replace(staging_path, options.output)'
# The dedicated final patch also covers footnotes. Small synthetic fixtures are
# passed to apply_edits only, not this manuscript-specific package workflow.
assert old in s
p.write_text(s.replace(old,new,1))
p=root/'scripts/build_title_edition.py'
s=p.read_text()
old="            assert existing.read(DOC)==expected_scaled, 'Unexpected scaled manuscript'"
new="            from normalize_arabic_parentheses import transform\n            assert transform(existing.read(DOC))==transform(expected_scaled), 'Unexpected scaled manuscript'"
assert old in s
s=s.replace(old,new,1)
old='    staging.replace(SOURCE)'
new='    from normalize_arabic_parentheses import patch as patch_parentheses\n    patch_parentheses(staging)\n    staging.replace(SOURCE)'
assert old in s
p.write_text(s.replace(old,new,1))
# Reproducible layout comparison for native footnotes after the RTL pass.
p=root/'scripts/apply_cover.py'
s=p.read_text()
old='                assert existing.read(k)==v,k\n            elif has_front'
new="                if k in ('word/footnotes.xml','word/endnotes.xml'):\n                    from normalize_arabic_parentheses import transform\n                    assert transform(existing.read(k))==transform(v),k\n                else:\n                    assert existing.read(k)==v,k\n            elif has_front"
assert old in s
p.write_text(s.replace(old,new,1))
