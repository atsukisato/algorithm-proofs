"""Prepare pop-stack submission files offline or update the two local READMEs."""

if __package__:
    from . import release_common as common
else:
    import release_common as common

ROOT = common.ROOT
REPO = common.REPO
PROJECT = "03-Random-pop-stack-sorting"
SLUG = "popstack"


def hexagon_notes(source, sha):
    """Expand manuscript macros for the standalone submission form."""
    title, author, abstract = common.paper_fields(source)
    return f"""# Hexagon submission worksheet

## Title

{title}

## Abstract

{abstract}

## Contributor and classification

- Confirm {author} and the associated ORCID iD.
- Suggested primary subject — math.CO (Combinatorics), with cs.DS as a possible cross-list
- Suggested MSC 2020 codes — 05A05, 68P10

## Disclosures to confirm

- Text generation — primarily AI-generated.
- Human understanding and review — pending the contributor's assessment.
- Tools — OpenAI Codex (GPT-6), Lean 4.36.0 and Mathlib v4.36.0.

## Proposed provenance statement

{author} selected the problem and the scope of the project.
OpenAI Codex developed the proof, drafted the manuscript, wrote the Lean
formalization and ran the build checks.

## Author comments (use only once the link is public)

The Lean formalization and verification instructions are available at
https://github.com/{REPO}/tree/{sha}/{PROJECT}

The Lean 4.36.0 declaration `PopStack.defant_conjecture` proves Theorem 1.
The formalization verifies the first hitting time in
`PopStack.finite_bounds` and derives
the pivot condition of `PopStack.pivot_criterion` from independent uniform labels.
It proves the mean limit and both tail bounds in `PopStack.main_theorem`. The declaration
`PopStack.convergence` gives convergence in probability and in finite L^p.

## Before submitting

Upload only hexagon.zip. Check the compiled manuscript, references and
disclosures. Review distribution rights and choose a license.
The contributor must decide whether to affirm each responsibility.

- [ ] I have no reason to believe the paper is incorrect.
- [ ] I believe the paper is of interest to the mathematical community.
- [ ] I have made a good faith effort to cite prior work accurately.
"""


def git(*args):
    return common.git(ROOT, *args)


def prepare(revision):
    common.prepare(ROOT, PROJECT, SLUG, revision, git, hexagon_notes)


def badges(palomar=None, version=None, hexagon=None):
    common.badges(ROOT, PROJECT, SLUG, palomar, version, hexagon)


def main():
    common.main(__doc__, prepare, badges)


if __name__ == "__main__":
    main()
