# Release the Hanoi paper and Lean proof

[Paper](../01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/paper/main.pdf) · [Lean proof](../01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/) · [General guide](../PUBLISHING.md)

Use the same Git commit for the manuscript and the formalization. Run the commands below in the repository root. Preparing files and editing badges work offline. Neither action changes repository visibility, submits a manuscript or registers a result.

## Prepare a snapshot

Use a clean checkout of the reviewed merge commit on `main`. Install Python 3.8 or newer and the [verification tools](../01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/#reproduction).

```sh
rev=$(git rev-parse HEAD)
./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/verify.sh
python3 scripts/hanoi_release.py prepare --revision "$rev"
out=".local/hanoi/$rev"
```

Compare `$out/preview.pdf` with the committed PDF. The preview was built from the single file inside `$out/hexagon.zip`. Copy submission paths from `$out/palomar.json`. The script reads committed files, so commit any corrections and repeat the checks on the new revision. Keep private links and credentials out of Git.

## Palomar

1. Review the [metadata](../01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/formalization.yaml) and [specification](../01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/Challenge.lean). The target is `Hanoi.main_theorem` on the stage scale. The analytic conversion to the continuous scale is in §5 of the paper.
2. Palomar requires a **public** GitHub repository. Before making anything public, review the entire history, other projects, distribution rights and any preprint restrictions. Confirm the pinned URL opens while signed out.
3. On GitHub, select **Actions → Hanoi Palomar preflight → Run workflow** on `main`. Check the author or maintainer box only if it applies to you. Equivalently, if you are a responsible author or maintainer, run

   ```sh
   gh workflow run hanoi-palomar.yml --ref main -f maintainer=true
   ```

4. Check the run's SHA against `$rev` and look for `status: pass` in the mechanical report. Private repositories and unchecked attestations skip the job. A skipped job provides no verification. The [manual workflow](../.github/workflows/hanoi-palomar.yml) pins both verifier references to the same commit and has read-only repository access. It performs the [official preflight](https://submit.palomar-registry.org/llms.txt) only.
5. Open the [submission form](https://submit.palomar-registry.org/). Use the repository, full SHA and paths in `palomar.json`. Leave the existing ID empty for a first submission. Select your actual relationship and authenticate with GitHub. The verification run and relationship are public. **Keep the status link private.**
6. Read the automated review. If you agree to permanent publication of the record and review, choose **Register**. Save the public ID and version. See [Palomar's guide](https://palomar-registry.org/how-to-submit) for revisions and withdrawal limits.

## Hexagon

1. Open the [submission form](https://hexagonmath.org/submit) and sign in with ORCID. Use `$out/hexagon.md` as a local worksheet. It extracts the title, contributor name and abstract from the submitted TeX. Check the suggested subject and tool versions.
2. Confirm **Primarily AI-generated text** and **Human understanding: some parts** if they still describe this version. Check the proposed provenance statement against what you reviewed. [Takuya Akiba's entry](https://hexagonmath.org/2612.04591v1) illustrates how these fields appear in public.
3. Upload only `$out/hexagon.zip`. It contains the pdfLaTeX source with the bibliography. Use the worksheet's GitHub link in the author comments once it is public. Link the registered Palomar version if available.
4. Preview the compiled manuscript and references. Confirm the contributors, distribution rights and your choice of license. Read the [deposit terms](https://hexagonmath.org/about). The three intellectual responsibilities cover correctness, mathematical interest and citation accuracy. Decide on each yourself before submitting. Once the work appears, save its public ID including the version suffix.

## Update both READMEs

Check that the public records identify this paper and the intended Git revision. Supply the actual IDs in the following commands, replacing the quoted placeholders. Each command updates one service independently.

```sh
python3 scripts/hanoi_release.py badges --palomar 'PALOMAR-YYYY-MM-DD-NNNNNN' --version 1
python3 scripts/hanoi_release.py badges --hexagon 'YYMM.NNNNNv1'
git diff -- README.md 01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/README.md
```

The script validates the ID formats locally. Verify the links before committing the README changes in a follow-up pull request. The official Palomar image tracks the latest registration status. Its link cites the specified version. The Hexagon badge and link both use the supplied version.
