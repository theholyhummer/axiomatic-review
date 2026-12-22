"""Independent author-requested proof correction; exact lexical rows."""
from pathlib import Path
from review_connected_philosophical_prose import convert as exact_convert
SOURCE=Path(__file__).resolve().parents[1]/'review/proof-lexical-example-cleanup.json'
def convert(src,reverse=False):
    return exact_convert(src,reverse=reverse,source=SOURCE,ban=True)
