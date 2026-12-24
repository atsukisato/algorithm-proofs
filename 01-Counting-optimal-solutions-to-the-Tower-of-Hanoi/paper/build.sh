#!/bin/sh
set -eu
cd "$(dirname "$0")"
latexmk -norc -pdf -halt-on-error -interaction=nonstopmode -file-line-error main.tex
if grep -Eq 'undefined (references|citations)|multiply defined|multiply-defined' main.log; then
    echo "Resolve references and citations before release." >&2
    exit 1
fi
