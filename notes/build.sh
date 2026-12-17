#!/bin/sh
# Rebuild in a private temporary directory, leaving all release files intact.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for src in *.tex
do
    name=$(basename "$src" .tex)
    for pass in 1 2 3
    do
        pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape \
            -output-directory="$out" "$src" >"$out/console" || {
            tail -n 20 "$out/console"
            exit 1
        }
    done
    if grep -E 'Overfull|Underfull|LaTeX Warning:|Package .* Warning:' "$out/$name.log"
    then
        exit 1
    fi
    if cmp -s "$out/$name.pdf" "$name.pdf"
    then
        echo "$name.pdf reproduced exactly"
    else
        echo "$name.pdf built successfully but differs from the archive"
    fi
done
