#!/bin/sh
# Build exactly the self-contained source distributed to readers.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp main.tex "$out/"
(
    cd "$out"
    latexmk -norc -pdf -halt-on-error -interaction=nonstopmode -file-line-error main.tex
    if grep -E 'undefined (references|citations)|multiply[- ]defined|Overfull|Missing character|Rerun to get' main.log; then
        echo "Resolve the LaTeX diagnostics above before release." >&2
        exit 1
    fi
)
if ! cmp -s "$out/main.pdf" main.pdf; then
    cp "$out/main.pdf" main.pdf
fi
