#!/bin/sh
# Type-check Theorem 1 and replay exactly its dependencies.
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
lake env lean CheckMain.lean
if [ "$full" = yes ]; then
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    lake env leanexport Hanoi -- Hanoi.main_theorem > "$work/main"
    lake env leanchecker --silent --from-export "$work/main"
    lake env con-ron --verified --jobs=1 --progress=1000 "$work/main"
    echo "Hanoi.main_theorem passed Lean and con-ron replay."
fi
