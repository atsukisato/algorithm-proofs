#!/bin/sh
# Build the project and audit the results and their dependencies.
set -eu
cd "$(dirname "$0")"
case "$#:${1-}" in
    0:|1:--full) full=yes ;;
    1:--main) full=no ;;
    *) echo "Usage: $0 [--main|--full]" >&2; exit 1 ;;
esac
if [ "$full" = yes ]; then sh paper/build.sh; fi
cd lean
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake --wfail build HalfSelection
lake env lean -DwarningAsError=true CheckMain.lean
if [ "$full" = yes ]; then
    # Only the independent statement has a deliberate statement placeholder.
    lake build Challenge
    # The export parser is linked into Lake's shared library.
    case "$(uname -s)" in
        Darwin) lib=libLake_shared.dylib ;;
        Linux)  lib=libLake_shared.so ;;
        *) echo "Use macOS or Linux for the local comparison." >&2; exit 1 ;;
    esac
    lake env lean -DwarningAsError=true --load-dynlib="$(lean --print-prefix)/lib/lean/$lib" \
        --run CheckStatements.lean
fi
