#!/bin/sh
set -eu

cd "$(dirname "$0")"
lean_bin=${LEAN_BIN:-lean}

"$lean_bin" --version
for module in PriorMinusOne.lean PriorMinusOneModels.lean PriorTwo.lean LaterInferences.lean AnnexEleven.lean RankDependence.lean NecessaryCondition.lean; do
    printf '%s\n' "$module"
    if ! checks=$("$lean_bin" "$module"); then
        printf '%s\n' "$checks"
        exit 1
    fi
    printf '%s\n' "$checks"
    printf '%s\n' "$checks" | awk '
        /does not depend on any axioms/ { checked++ }
        /depends on axioms:/ { unverified = 1 }
        END { exit(!checked || unverified) }
    '
done
