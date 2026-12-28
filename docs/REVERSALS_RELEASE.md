# Release the length-weighted reversals paper and Lean proof

[Manuscript](../04-Sorting-by-length-weighted-reversals/paper/main.pdf) · [Lean proof](../04-Sorting-by-length-weighted-reversals/lean/Reversals/Main.lean) · [Publishing guide](../PUBLISHING.md)

Use the same full Git commit SHA for the paper, proof and preflight. After merging the project, regenerate the files for the exact revision intended for submission.

## Prepare a snapshot

From the repository root in a clean checkout, use Python 3.8 or newer and the [verification tools](../04-Sorting-by-length-weighted-reversals/#reproduction).

```sh
rev=$(git rev-parse HEAD)
./04-Sorting-by-length-weighted-reversals/verify.sh --full
python3 scripts/reversals_release.py prepare --revision "$rev"
out=".local/reversals/$rev"
cmp "$out/preview.pdf" 04-Sorting-by-length-weighted-reversals/paper/main.pdf
```

The preparation script reads committed files, rebuilds the PDF from the source in the ZIP and reads the comparison targets from the same commit. The script runs locally and makes no submissions. If the PDFs differ, inspect the differences before uploading. Keep the worksheets, private status links and upload files outside Git.

## Palomar

Review [formalization.yaml](../04-Sorting-by-length-weighted-reversals/lean/formalization.yaml), [Challenge.lean](../04-Sorting-by-length-weighted-reversals/lean/Challenge.lean) and the target list in [comparator.json](../04-Sorting-by-length-weighted-reversals/lean/comparator.json). In particular, check the reversal length, the order of the minimum and maximum, the boundary cases at exponents zero, one and two, and the quantifiers making the constants independent of both parameters. Compare the independent statement with `Reversals.main_theorem` in [Main.lean](../04-Sorting-by-length-weighted-reversals/lean/Reversals/Main.lean).

1. Confirm that the exact commit is publicly accessible. The [workflow](../.github/workflows/reversals-palomar.yml) uses read-only repository permissions and pins both references to the same [Palomar pipeline](https://submit.palomar-registry.org/llms.txt).
2. Once the workflow is on the default branch, a responsible author or maintainer can use **Actions → Reversals Palomar preflight → Run workflow** on the intended branch and check the maintainer box. For `main`, the equivalent command is `gh workflow run reversals-palomar.yml --ref main -f maintainer=true`.
3. During initial branch review, the maintainer `atsukisato` can request the same full check by including `[palomar-preflight]` in the tip commit message and pushing `project/04-weighted-reversals` to the public upstream repository. The marker carries the same author or maintainer declaration as the manual checkbox.
4. Match the workflow's SHA against `$rev` and look for `status: pass` in the mechanical report. A skipped job gives no result. Registration is a separate step.
5. When ready, use `$out/palomar.json` in the [submission form](https://submit.palomar-registry.org/). Leave the existing ID blank for a first submission. Authenticate and select your actual relationship. Keep the status link private. Review the automated assessment and [registration terms](https://palomar-registry.org/how-to-submit) before choosing **Register**.

## Hexagon

1. Check the title, abstract, author, classification, suggested disclosure and Lean declarations in `$out/hexagon.md`. Assess your own understanding and review of this version.
2. Upload only `$out/hexagon.zip` to the [submission form](https://hexagonmath.org/submit). It contains a self-contained `main.tex`. Check the preview against `$out/preview.pdf`, especially the uniform bound and the table of fixed exponents.
3. Check the commit link and add the versioned Palomar link when available. Review the [deposit terms](https://hexagonmath.org/about), distribution rights and license. The contributor must decide each responsibility concerning correctness, mathematical interest and citations before submission.

## After publication

Verify each public record against the intended revision. Replace the placeholders with the issued identifiers. Each command updates one service's badge for project 04 in both READMEs.

```sh
python3 scripts/reversals_release.py badges --palomar 'PALOMAR-YYYY-MM-DD-NNNNNN' --version 1
python3 scripts/reversals_release.py badges --hexagon 'YYMM.NNNNNv1'
git diff -- README.md 04-Sorting-by-length-weighted-reversals/README.md
```
