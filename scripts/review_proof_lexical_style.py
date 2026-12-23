"""Apply lexical corrections, then the author's scoped opening revision."""
from pathlib import Path
from review_connected_philosophical_prose import convert as exact_convert
from review_wasl_opening import convert as opening

SOURCE = Path(__file__).resolve().parents[1] / 'review/proof-lexical-example-cleanup.json'


def convert(src, reverse=False):
    if reverse:
        prior = opening(src, reverse=True)
        return exact_convert(prior or src, reverse=True, source=SOURCE, ban=True) or prior
    proof = exact_convert(src, source=SOURCE, ban=True)
    return opening(proof or src) or proof
