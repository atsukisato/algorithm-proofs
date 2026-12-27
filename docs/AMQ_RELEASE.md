# Release the bounded-deletion paper and Lean proof

[Manuscript](../02-Approximate-membership-with-bounded-deletions/paper/main.pdf) · [Lean proof](../02-Approximate-membership-with-bounded-deletions/lean/) · [Publishing guide](../PUBLISHING.md)

Use one exact Git commit for the paper, proof and preflight. A merge or any later change produces a different revision. Repeat these steps for the commit intended for submission.

## Prepare a snapshot

From a clean checkout, use Python 3.8 or newer and the [verification tools](../02-Approximate-membership-with-bounded-deletions/#reproduction).

```sh
rev=$(git rev-parse HEAD)
./02-Approximate-membership-with-bounded-deletions/verify.sh --full
python3 scripts/amq_release.py prepare --revision "$rev"
out=".local/amq/$rev"
cmp "$out/preview.pdf" 02-Approximate-membership-with-bounded-deletions/paper/main.pdf
```

The script reads the committed files and rebuilds the preview from the single source in the ZIP. Keep the worksheet, submission details and private status links outside Git. The local commands do not submit anything.

## Palomar

Review [formalization.yaml](../02-Approximate-membership-with-bounded-deletions/lean/formalization.yaml) and [Challenge.lean](../02-Approximate-membership-with-bounded-deletions/lean/Challenge.lean). The targets are `AMQ.main_theorem` and `AMQ.main_cases`. The two placeholders belong only to the independent specification.

1. Confirm that the exact commit is publicly accessible. The [workflow](../.github/workflows/amq-palomar.yml) uses read-only repository permissions and pins both references to the same [Palomar pipeline](https://submit.palomar-registry.org/llms.txt).
2. Once the workflow is on the default branch, a responsible author or maintainer can run **Actions → AMQ Palomar preflight → Run workflow** on the intended branch and check the maintainer box. For `main`, the equivalent command is `gh workflow run amq-palomar.yml --ref main -f maintainer=true`.
3. For the initial branch review, the maintainer `atsukisato` can request the same full check by including `[palomar-preflight]` in the tip commit message and pushing `project/02-bounded-deletions` to the public upstream repository. This marker represents the same author or maintainer declaration as the manual checkbox.
4. Match the run's full SHA with `$rev` and check for `status: pass` in the mechanical report. A skipped job gives no result. A preflight does not register the theorem.
5. When ready to submit, use `$out/palomar.json` in the [submission form](https://submit.palomar-registry.org/). Leave the existing ID blank for a first submission. Authenticate and select your actual relationship. Keep the status link private. Review the automated assessment and the [registration terms](https://palomar-registry.org/how-to-submit) before choosing **Register**.

## Hexagon

1. Check the title, abstract, author, suggested classification and proposed AI disclosure in `$out/hexagon.md`. Assess your own understanding and review of this version.
2. Upload only `$out/hexagon.zip` to the [submission form](https://hexagonmath.org/submit). It contains a self-contained `main.tex`. Check the site's preview against `$out/preview.pdf`, including the table, equations and references.
3. Check the commit link and add the versioned Palomar link when available. Review the [deposit terms](https://hexagonmath.org/about), distribution rights and license. The contributor must decide each responsibility concerning correctness, mathematical interest and citations before submission.

## After publication

Verify both records against the intended revision. Replace the placeholders with the issued identifiers. Each command updates only its service's badge for project 02 in both READMEs.

```sh
python3 scripts/amq_release.py badges --palomar 'PALOMAR-YYYY-MM-DD-NNNNNN' --version 1
python3 scripts/amq_release.py badges --hexagon 'YYMM.NNNNNv1'
git diff -- README.md 02-Approximate-membership-with-bounded-deletions/README.md
```
