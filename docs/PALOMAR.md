# Register a Lean proof with Palomar

[Publishing guide](../PUBLISHING.md) | [Submission guide](https://palomar-registry.org/how-to-submit) | [Official policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) | [Submission form](https://submit.palomar-registry.org/)

Each Palomar entry covers one Comparator configuration at a specific commit in a public GitHub repository. A configuration can cover several theorems. Start by choosing which claims from the paper to register and stating the assumptions behind each claim.

This guide covers submission through the website. We checked the official requirements on 2026-12-25. For Hanoi, use the [project checklist](HANOI_RELEASE.md).

## 1. Check the entire repository

Even if you select only `01-Example-result/lean`, **files in other projects can cause verification to fail**. Check these constraints whenever you add a project.

- The [root license](../LICENSE) covers the whole repository. Check compatibility with coauthors’ agreements and existing code. Set each project's `project.license` to the exact SPDX identifier that Palomar detects.
- Keep the checkout at or below 500 MiB. Exclude Git submodules, Git LFS pointers, compiled Lean files and native build artifacts. Store large datasets separately and document where to find them, which version to use, the expected checksum and how to regenerate them.
- Use the `module` header in every `.lean` file, including those outside the selected project. Keep each file within 10,000 lines, counting blanks and comments. Only `lakefile.lean` is exempt from the header requirement. Palomar rejects `.lean` symlinks. The Challenge file must fit within both 1,000 lines and 100 KiB.
- Keep templates under version control with the `.in` suffix. The generated list reversal example tests the setup. Replace it with the research result before submission.

## 2. Prepare the Lean project

| File in `lean/` | What to include |
| --- | --- |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pin Lean and its dependencies. Use exactly one Lakefile, either `lakefile.toml` or `lakefile.lean`. Commit the generated manifest. |
| `Challenge.lean` | State the definitions and claims readers should inspect. The starter proves its example directly. Hanoi uses one `sorry` in this separate specification. Keep solution imports out of the specification and vice versa. |
| `Solution.lean` | Prove the declarations with the same fully qualified names and types. Split supporting lemmas into separate modules as needed and include them in the Lake build. |
| `Audit.lean` | Run `#print axioms` for each theorem. This repository uses the file for local checks. |
| `comparator.json` | List the modules and declarations to compare. If another module contains the proofs, set `solution_module` accordingly. |
| `formalization.yaml` | Record sources, contributions and review history. Use the official template linked below. |
| `README.md` | Explain each theorem in plain language. Map it to the paper and document additional assumptions, gaps in verification and steps to reproduce the checks. |

Avoid importing Challenge and Solution into the same module because both declare the same names. For conditional results, state the hypotheses explicitly as theorem arguments. Check that each proof depends only on the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. Dependencies on `sorryAx`, `Lean.ofReduceBool` (from `native_decide`) or custom axioms are disallowed.

### Complete the metadata

Start with the current [official formalization.yaml template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/formalization.yaml). The project generator leaves authorship, license and reviewer details for you to supply.

1. Enter the title, public abstract, human authors, responsible maintainers, license, subject classification (e.g. `cs.DS`), applicable MSC codes and the repository's role.
2. In `sources`, give the mathematical references and explain how each relates to the result. If the formalization first presents the result, use `type: original-proof` with `relationship: other`. Use `independently-proves` for a new proof of a known result, `formalizes` for a formalization of an existing proof and `adapts` for an adaptation. List prior formalizations separately.
3. Fill in `automation.methods` and `review.status`. Explain what people and AI tools each contributed, how the formalization differs from the paper and what limitations remain. Replace every `TEMPLATE` placeholder and sample value.

## 3. Build the proof and compare the statements

The starter project uses Lean 4.36.0 and the standard library. Check the [supported toolchains](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json) before submitting. If you add Mathlib, match its `lean-toolchain` exactly.

For the starter example on macOS, run these commands from its `lean/` directory. For Hanoi, use `./verify.sh` from the numbered directory instead.

```sh
lake --wfail build Solution Challenge
lake env lean Audit.lean
```

The first command builds both modules with warnings treated as errors. Inspect the second command's output for axiom dependencies. A successful build alone cannot establish that the two statements agree.

On Linux with bubblewrap (`bwrap`), run Comparator from the same `lean/` directory.

```sh
lake comparator --config comparator.json
```

To test a fixed commit with the official verification workflow, follow the [PalomarSubmission manual run example](https://github.com/PalomarRegistry/PalomarSubmission). When calling it from your own GitHub Actions workflow, pin `uses` and `pipeline_commit` to the same full SHA of the verifier. Set `commit` to **the SHA of your research project**. For full mechanical verification, set `mode: full` and `execution_profile: palomar-standard-v1`. Include the paths and your relationship to the project in `options` as shown below. This check leaves submission and registration to you.

## 4. Submit, review and register

Open the [submission form](https://submit.palomar-registry.org/). Enter all paths relative to the repository root.

| Field | Example or instructions |
| --- | --- |
| Repository | `atsukisato/algorithm-proofs` |
| Commit | Paste the full 40-character SHA of a public commit. Branch names and abbreviated SHAs are invalid. |
| Comparator configuration | Select `01-Example-result/lean/comparator.json`. |
| Project directory | `01-Example-result/lean` |
| Formalization metadata | Leave blank for the default location or specify `01-Example-result/lean/formalization.yaml`. |
| Existing Palomar ID | Leave blank for a first submission or a retry before registration. Supply the existing ID when revising a registered result. |
| Your relationship | Choose the applicable role (responsible author, maintainer or person with approval from either). |

1. Check the public description and selected declarations. Sign in with GitHub to confirm write access and submit. The verification run, commit, declared relationship and any evidence of approval become public. Omit private information.
2. **Keep the status page URL private.** Anyone with the link can read the review, register the result or withdraw the submission. Keep it out of the repository and issue tracker.
3. Check the mechanical verification report and read the automated review. If changes are needed, commit them and resubmit with the new SHA. Withdrawing before registration leaves the public verification run visible.
4. Choose **Register** only if you agree to permanent publication of the record and review. Once the registry update is live, open the public entry and verify the ID, version, declarations and commit SHA. Ordinary withdrawal is unavailable after registration.
5. Add the link with both the ID and `version` to the [repository index](../README.md) and the project README. Keep this citation link even if you add a badge, since badges follow the latest version. For a correction, reuse the ID with a new SHA. Register a distinct mathematical result under a new ID.
