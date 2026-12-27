"""Prepare Hanoi submission files offline or update the two local README files."""

if __package__:
    from . import release_common as common
else:
    import release_common as common

ROOT = common.ROOT
REPO = common.REPO
PROJECT = "01-Counting-optimal-solutions-to-the-Tower-of-Hanoi"
SLUG = "hanoi"


def hexagon_notes(source, sha):
    """Generate a local form worksheet from this manuscript's TeX layout."""
    title, author, abstract = common.paper_fields(source)
    return f"""# Hexagon submission worksheet

## Title

{title}

## Abstract

{abstract}

## Contributor and classification

- Confirm {author} and the associated ORCID iD.
- Suggested primary subject — math.CO (Combinatorics)
- Related subject — cs.DM (Discrete Mathematics)
- MSC 2020 — 05A16, 68R05

## Disclosures to confirm

- Primarily AI-generated text
- Human understanding: some parts
- Tools — OpenAI Codex (GPT-6) and Lean 4.36.0 without Mathlib

## Proposed provenance statement

I have checked and understood parts of the argument. OpenAI Codex drafted
most of the manuscript and assisted with the Lean proofs and verification.

## Author comments (use only once the link is public)

The Lean formalization and verification instructions are available at
https://github.com/{REPO}/tree/{sha}/{PROJECT}
Lean verifies the stage-normalized limits and the numerical bounds.
Section 5 gives the analytic conversion to the continuous scale.

## Before submitting

Upload hexagon.zip only. Check the compiled proof, all nine references and
the disclosures. Review your distribution rights and choose a license.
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
