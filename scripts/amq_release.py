"""Prepare bounded-deletion submission files offline or update the two local READMEs."""

import re

if __package__:
    from . import release_common as common
else:
    import release_common as common

ROOT = common.ROOT
REPO = common.REPO
PROJECT = "02-Approximate-membership-with-bounded-deletions"
SLUG = "amq"


def hexagon_notes(source, sha):
    """Expand manuscript macros for the standalone submission form."""
    title, author, abstract = common.paper_fields(source)
    macros = {"eps": r"\varepsilon", "bits": r"\log_2"}
    abstract = re.sub(r"\\(eps|bits)\b", lambda m: macros[m[1]], abstract)
    return f"""# Hexagon submission worksheet

## Title

{title}

## Abstract

{abstract}

## Contributor and classification

- Confirm {author} and the associated ORCID iD.
- Suggested primary subject — cs.DS (Data Structures and Algorithms)
- Suggested MSC 2020 codes — 68P05, 68Q25

## Disclosures to confirm

- Text generation — primarily AI-generated.
- Human understanding and review — pending the contributor's assessment.
- Tools — OpenAI Codex (GPT-6), Lean 4.36.0 and Mathlib v4.36.0.

## Proposed provenance statement

{author} selected the problem and the scope of the main theorem.
OpenAI Codex developed the proof, drafted the manuscript, wrote the Lean
formalization and ran the build checks.

## Author comments (use only once the link is public)

The Lean formalization and verification instructions are available at
https://github.com/{REPO}/tree/{sha}/{PROJECT}

The declarations `AMQ.main_theorem` and `AMQ.main_cases` give the space
bounds and the three deletion regimes in Theorem 1. The exact linear
coefficient at the critical scale remains open.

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
