#!/bin/sh
set -eu

cd "$(dirname "$0")"
lean_bin=${LEAN_BIN:-lean}
toolchain=$(cat lean-toolchain)
expected_version=${toolchain#*:v}
actual_version=$("$lean_bin" --short-version)
if [ "$actual_version" != "$expected_version" ]; then
    printf 'Expected Lean %s, found %s\n' "$expected_version" "$actual_version" >&2
    exit 1
fi

compiled_modules=$(mktemp -d)
trap 'rm -rf "$compiled_modules"' EXIT

"$lean_bin" --version
set --
# Compile local dependency roots before the alphabetical sweep. The later glob
# skips modules whose .olean was already produced here.
for source in ./BookProofs.lean ./QabliTwoBindingSemantics.lean ./*.lean; do
    filename=${source##*/}
    module=${filename%.lean}
    if [ -f "$compiled_modules/$module.olean" ]; then
        continue
    fi
    printf '%s\n' "$filename"
    if grep -nE \
        -e '(^|[[:space:]])(skipKernelTC|debug\.skipKernelTC)([[:space:]]|$)' \
        -e 'set_option[[:space:]]+warningAsError[[:space:]]+false' \
        -e '^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*unsafe([[:space:]]|$)' \
        "$source"; then
        printf 'Lean verification cannot be disabled in %s\n' "$filename" >&2
        exit 1
    fi
    LEAN_PATH="$compiled_modules" "$lean_bin" --trust=0 -DwarningAsError=true \
        -o "$compiled_modules/$module.olean" "$source"
    set -- "$@" "$module"
done

# Optional generated certificate: compile and audit it with the book.
if [ -n "${WASL_CLOSURE_AUDIT:-}" ]; then
    cp "$WASL_CLOSURE_AUDIT" "$compiled_modules/ClosureGate.lean"
    LEAN_PATH="$compiled_modules" "$lean_bin" --root="$compiled_modules" \
        --trust=0 -DwarningAsError=true \
        -o "$compiled_modules/ClosureGate.olean" "$compiled_modules/ClosureGate.lean"
    set -- "$@" ClosureGate
fi

audit_source="$compiled_modules/CheckProofAxioms.lean"
{
    for module in "$@"; do
        printf 'import %s\n' "$module"
    done
    cat ../scripts/check_lean_axioms.lean
} > "$audit_source"
LEAN_PATH="$compiled_modules" "$lean_bin" --root="$compiled_modules" \
    --trust=0 -DwarningAsError=true "$audit_source"
