#!/bin/sh
# Type-check Theorem 1. In full mode, compare the specification and replay the proof.
set -eu
cd "$(dirname "$0")"
case "$#:${1-}" in
    0:|1:--full) full=yes ;;
    1:--main) full=no ;;
    *) echo "Usage: $0 [--main|--full]" >&2; exit 1 ;;
esac

if [ "$full" = yes ]; then sh paper/build.sh; fi
cd lean
(
    cd vendor/frame-stewart
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c SHA256SUMS >/dev/null
    else
        shasum -a 256 -c SHA256SUMS >/dev/null
    fi
)
lake --wfail build Hanoi
lake env lean -DwarningAsError=true CheckMain.lean
if [ "$full" = yes ]; then
    # Only the independent statement has a deliberate proof placeholder.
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
