#!/bin/sh
# From a trusted checkout, run the paper, Lean, and independent counting checks.
set -eu
cd "$(dirname "$0")"
case "$#" in
    0) full=no ;;
    1) if [ "$1" != --full ]; then echo "Usage: $0 [--full]" >&2; exit 2; fi
       full=yes ;;
    *) echo "Usage: $0 [--full]" >&2; exit 2 ;;
esac

for py in "${PYTHON:-python3}" python3.14 python3.13 python3.12 python3.11 python3.10; do
    if command -v "$py" >/dev/null 2>&1 &&
       "$py" -c 'import sys; sys.exit(sys.version_info < (3, 10))'; then
        break
    fi
    py=
    if [ -n "${PYTHON:-}" ]; then break; fi
done
if [ -z "$py" ]; then
    echo "Set PYTHON to a Python 3.10 or newer interpreter." >&2
    exit 1
fi
"$py" --version
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$py" checks/lean_sources.py
sh paper/build.sh
(
    cd lean
    lake --wfail build Solution Challenge
    lake env lean Audit.lean > "$work/axioms"
    cat "$work/axioms"
    allowed='(propext|Classical[.]choice|Quot[.]sound)'
    if [ "$(wc -l < "$work/axioms")" -ne "$(grep -c '^#print axioms ' Audit.lean)" ] ||
       grep -Ev "^'Hanoi[.][^']+' (does not depend on any axioms|depends on axioms: \[$allowed(, $allowed)*\])$" "$work/axioms"; then
        echo "Unexpected axiom audit output." >&2
        exit 1
    fi
    case "$(uname -s)" in
        Darwin) lib=libLake_shared.dylib ;;
        Linux)  lib=libLake_shared.so ;;
        *) echo "Use macOS or Linux for the local kernel replay." >&2; exit 1 ;;
    esac
    lake env lean --load-dynlib="$(lean --print-prefix)/lib/lean/$lib" --run CheckStatements.lean
)
"$py" checks/test_counts.py
"$py" checks/test_exact.py
if [ "$full" = yes ]; then
    echo "Recomputing both constants through stage 42..."
    "$py" checks/constants.py > "$work/result"
    diff -u checks/expected.txt "$work/result"
    cat "$work/result"
    "$py" checks/precision.py
else
    echo "Use --full to recompute the stage-42 bit lengths."
fi
