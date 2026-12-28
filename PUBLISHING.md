# Publishing an algorithmic result

For build, archive, preflight and badge commands, follow the checklist for [Hanoi](docs/HANOI_RELEASE.md), [approximate membership](docs/AMQ_RELEASE.md), or [pop-stack sorting](docs/POPSTACK_RELEASE.md).

Give each independently citable result one numbered directory. Its README should answer three questions. What did we learn? Which claims have been checked? How can a reader reproduce those checks?

Write the paper, documentation, code comments, figures, and release notes in **English**. Use **Japanese** for the text of an X (Twitter) post. Keep the draft local.

| Result | What to prepare | Where to publish |
| --- | --- | --- |
| Short proof, counterexample, or alternative proof | A README with the problem, claim, argument, and sources | GitHub |
| Computational finding or exact result for a finite range | Code, inputs, expected results, and a README | GitHub, plus Hexagon for a paper |
| General theorem | A paper and a README | GitHub and Hexagon |
| Theorem formalized in Lean | A self-contained Lake project and a README | GitHub, optionally Palomar and Hexagon |

The layout below is a convention for this repository. We checked the submission requirements on 25 December 2026. Consult the linked official guides again before submitting.

## 1. Start a project

Start each new result on its own local branch from an up-to-date `main`. Use `project/NN-short-name` with the next project number. Keep drafts local until they are ready to share.

```sh
git switch main
git pull --ff-only origin main
git switch -c project/01-example
```

From the repository root, choose one command. The generator uses Python 3.8 or later and the standard library.

```sh
python3 scripts/new_project.py "Example result"
python3 scripts/new_project.py "Example result" --paper
python3 scripts/new_project.py "Example result" --paper --lean
```

The first project is `01-Example-result/`. Each invocation takes the next number above the highest existing one. Use `--lean` alone for a formalization without a paper. For titles containing formulas or punctuation, supply a directory name with `--slug Short-English-title` and typeset the title in TeX. The generator creates files locally and leaves Git untouched.

- Build the paper with pdfLaTeX and latexmk. For Lean, install [elan](https://github.com/leanprover/elan). Replace the list reversal example before publishing.
- To add a paper or proof later, copy the relevant directory from [templates](templates/), remove the final `.in` suffixes, fill in the title placeholders, and add the new links to the project README.
- Keep corollaries with their main theorem. Retain the project number and path for corrections and extensions. Give an independent result its own directory.

### Project layout

| Path | Purpose |
| --- | --- |
| [README.md](README.md) | Index of published results, newest first. Include the date, title, one-sentence result, scope of verification, and links. |
| `01-Example-result/README.md` | Problem, result, previous work, proof idea, evidence for each claim, reproduction steps, contributions, and version history |
| `paper/` | Manuscript, bibliography, figures, build script, and reader-facing PDFs |
| `lean/` | A separate Lake project with statements, proofs, pinned dependencies, and verification instructions |
| `checks/` | Optional exhaustive searches, certificates, checkers, and small test cases |
| `experiments/` | Optional data sources, environment, seeds, trial counts, analysis, and figure generation |
| `demo/` | Optional visualization or worked example |

Paths from `paper/` onward are relative to the numbered project.

## 2. Decide what belongs in Git

Commit what readers need to read, reproduce, or audit the result. Keep published PDFs alongside their sources so a reader can open the paper directly on GitHub. The shared rules are in [.gitignore](.gitignore).

| Area | Commit | Keep local |
| --- | --- | --- |
| Repository | Index, guides, scripts, reusable templates, license, and shared Git rules | Unpublished work and X drafts in `.drafts/`, personal settings in `.local/`, credentials and private status links |
| Paper | `main.tex`, `main.pdf`, companion papers, figures, styles, bibliography sources, and build scripts | TeX intermediates, preview copies in `.drafts/`, and the upload archive `hexagon.zip` |
| Lean | Source files, `lean-toolchain`, Lakefile, `lake-manifest.json`, Comparator configuration, and formalization metadata | `.lake/`, downloaded packages, and compiled files |
| Checks | Checkers, small certificates, fixtures, and expected outputs such as `checks/fixtures/case.out` | Temporary searches, logs, and generated candidates in `checks/runs/` |
| Experiments | Scripts, dependency locks, configurations, seeds, small inputs, and curated tables in `experiments/results/` | Downloadable inputs in `experiments/downloads/` and per-run output in `experiments/runs/` |
| Demo | Source, distributable assets, and any self-contained page linked from the README | Installed dependencies, caches, and intermediate builds |

Keep public configuration examples free of secrets. For large datasets or certificates, record an archive URL, version, checksum, and retrieval instructions. Preserve irreplaceable inputs before cleaning a work directory. Palomar checks the whole repository, including other projects. See the [repository limits](docs/PALOMAR.md).

Place private drafts in an ignored directory from the start. A public branch can expose its entire history. Ignore rules only affect untracked files. To inspect a specific exclusion, run `git check-ignore -v -- path/to/file`. If a generated file is a required source, such as a hand-maintained `.bbl`, add a narrow exception in the project's `.gitignore` and explain why.

## 3. Connect each claim to its evidence

State the input model, assumptions, cost measure, and improvement over prior work. Distinguish worst-case, expected, and amortized bounds. Specify the parameter range and what hidden constants depend on. For example, a comparison bound alone says little about running time or memory.

In the paper, introduce the main theorem, compare prior work under the same model, illustrate the algorithm on a small input, then prove correctness and resource bounds. Check the original sources, theorem numbers, and publication dates before claiming a record.

Use one row per claim in the project README. These rows illustrate the format.

| Claim | Scope | Where to check | Outside the claim |
| --- | --- | --- | --- |
| Theorem 1, correctness | All input lengths | Paper §3 and `Example.correct` in `lean/Solution.lean` | Running time |
| Proposition 2, optimality | All inputs of lengths 1–12 | Enumeration and certificate checker in `checks/` | Lengths 13 and above |
| Figure 1, measured cost | Specified samples and hardware | Reproduction commands in `experiments/` | A universal bound |

Record human contributions, the role of AI, tool versions, and the extent of independent review. Compare the formal statement with the intended claim, including quantifier order, empty inputs, ties, and boundary cases.

## 4. Publish a fixed GitHub revision

Project 05 has a [release checklist for half-selection networks](docs/HALF_SELECTION_RELEASE.md) covering the offline snapshot, Palomar preflight, Hexagon archive and badges.

Project 04 has a [release checklist for length-weighted reversals](docs/REVERSALS_RELEASE.md) covering the offline snapshot, Palomar preflight, Hexagon archive and badges.

Set `p` to the project directory and run these checks from the repository root.

```sh
p=01-Example-result
if test -x "$p/verify.sh"; then
  "$p/verify.sh"
else
  if test -f "$p/paper/build.sh"; then sh "$p/paper/build.sh"; fi
  if test -d "$p/lean"; then
    (cd "$p/lean" && lake --wfail build Solution Challenge && lake env lean Audit.lean)
  fi
fi
git status --short --untracked-files=all
```

- [ ] Replace `Draft`, `TODO`, and `Template.reverse_length` in the project. Check references, inspect the PDF, and reproduce the stated results.
- [ ] Confirm contributor approval, distribution rights, and the target venue's anonymity and preprint policies. Check compatibility with the [repository license](LICENSE). For Palomar, complete the [additional checks](docs/PALOMAR.md).
- [ ] Review the files and history to be published. Check that no private material is included and that all required inputs and lockfiles are present.

```sh
# Include shared files on the first release.
git add -- .gitignore README.md PUBLISHING.md docs scripts templates
if test -f LICENSE; then git add -- LICENSE; fi

# Review the exact release contents for each project.
git add -- "$p"
git diff --cached --stat
git diff --cached --check
git diff --cached
```

After reviewing the staged changes, commit on the project branch. Push only when ready to share that branch.

```sh
git commit -m "Prepare $p for publication"
git push -u origin HEAD
```

Merge the reviewed project into `main` through a pull request. Use the merged commit for permanent links and submissions, especially after a squash merge. With `p` still set, run

```sh
git switch main
git pull --ff-only origin main
rev=$(git rev-parse HEAD)
printf 'https://github.com/atsukisato/algorithm-proofs/tree/%s/%s\n' "$rev" "$p"
```

Open the resulting URL while signed out. In a fresh clone, run `git checkout --detach "$rev"` and repeat the README instructions.

**Save the full 40-character commit SHA.** Use it for both the paper and the formalization. Add publication IDs to the READMEs in a later commit so the links keep pointing to the verified revision.

## 5. Submit the paper or proof

Either submission can come first. Register with Palomar first if you want to include the versioned registry link in the Hexagon author comments.

### Hexagon

[Submission requirements](https://hexagonmath.org/about) · [Submission form](https://hexagonmath.org/submit)

Prepare **pdfLaTeX sources**. A self-contained `main.tex` suffices. Include any required figures, bibliographies, and styles at their relative paths. Keep Lean and experiment code on GitHub.

Build from the exact files you plan to submit. The example uses the saved `p` and `rev`. Append any needed paths, such as `references.bib` or `figures/`, after `main.tex`. A ZIP may be up to 100 MiB, with a 250 MiB limit for the ZIP and its extracted contents together.

```sh
out=$(mktemp -d)
git archive --format=zip --output="$out/hexagon.zip" "${rev}:$p/paper" main.tex
unzip -q "$out/hexagon.zip" -d "$out/source"
(cd "$out/source" && latexmk -norc -pdf -halt-on-error main.tex)
printf '%s\n' "$out/hexagon.zip"
```

1. Check citations, figures, theorem numbers, and page layout in the rebuilt PDF.
2. Sign in with ORCID. Confirm the title, abstract, subject, contributors, and distribution license. Describe AI use and the extent of human understanding and review. List AI systems as tools.
3. Put the pinned GitHub URL in the author comments. Inspect the preview, submit, and save the versioned URL and citation after moderation. The public record and version history remain after withdrawal.

### Palomar

Follow the [registration guide and example form](docs/PALOMAR.md). Select the same commit, the project's `lean/` directory, and its Comparator configuration. Distinguish mechanical verification, automated review, and registration. Attribute registration only to the declarations covered by that record. Neither service certifies novelty or provides human peer review.

## 6. Update the index and announce the result

1. Add the release date, [permanent GitHub link](https://docs.github.com/en/repositories/working-with-files/using-files/getting-permanent-links-to-files), Hexagon version, and Palomar ID and version to the project README as available.
2. Update the root index. Use the [first project](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/) as a worked example of how to separate the paper, the executable checks, and the verified statements. Verify the links and publish these documentation changes in a separate commit.
3. Draft the X post in Japanese under `.drafts/`, for example in `.drafts/twitter.md`. Lead with the result and the previous bound. Use a small example to explain the bottleneck and the idea that addresses it. State exactly what was checked, then link the paper, verification record, and project. Split a long explanation into a thread.

For a revision, explain what changed and which claims it affects. Repeat the relevant checks at the new SHA. Retain previous links and track the paper and proof versions separately. If a claim needs correction, link the correction from the original announcement where possible.

## Worked example

Takuya Akiba's *Comparison sorting with polynomially sublinear excess* links the paper and the registered proof to the same GitHub revision, `06613513…`.

| Resource | What to look for |
| --- | --- |
| [Index](https://github.com/iwiwi/algorithm-proofs) and [project](https://github.com/iwiwi/algorithm-proofs/tree/main/01-Comparison-sorting-with-polynomially-sublinear-excess) | The index distinguishes finite checks, conditional proofs, and full formalizations. The project connects the paper, companion guides, and reproduction steps. |
| [Hexagon v1](https://hexagonmath.org/2612.04591v1) and [paper §6](https://hexagonmath.org/pdf/2612.04591v1#page=12) | The paper covers sorting and batch insertion. It maps claims to Lean declarations and describes AI use and human review. |
| [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000013&version=1) and [pinned configuration](https://github.com/iwiwi/algorithm-proofs/blob/06613513039a31efdceda39b2d30078463afa3c1/01-Comparison-sorting-with-polynomially-sublinear-excess/lean/comparator.json) | The registration compares `ComparisonSorting.live_solution`, the sorting bound. |
| [X announcement](https://x.com/iwiwi/status/2134554500442833147?s=20) | A binary search example explains the cost of rounding before the post links to all three resources. |
