"""Prepare half-selection submission files offline or update local badges."""

import json

if __package__:
    from . import release_common as common
else:
    import release_common as common

ROOT = common.ROOT
REPO = common.REPO
PROJECT = "05-Half-selection-networks"
SLUG = "half-selection"


def git(*args):
    return common.git(ROOT, *args)


def targets(sha):
    """Read the comparison targets from the paper's exact revision."""
    config = json.loads(git("show", f"{sha}:{PROJECT}/lean/comparator.json"))
    names = config.get("theorem_names") if isinstance(config, dict) else None
    if not isinstance(names, list) or not names or not all(
        isinstance(name, str) and name.strip() for name in names
    ):
        raise ValueError("Expected named theorem targets in lean/comparator.json")
    return ", ".join(f"`{name}`" for name in names)


def hexagon_notes(source, sha):
    title, author, abstract = common.paper_fields(source)
    return f"""# Hexagon submission worksheet

## Title

{title}

## Abstract

{abstract}

## Contributor and classification

- Confirm {author} and the associated ORCID iD.
- Suggested primary subject — cs.DS (Data Structures and Algorithms), with math.CO as a possible cross-list
- Suggested MSC 2020 codes — 68P10, 68Q25

## Disclosures to confirm

- Text generation — primarily AI-generated.
- Human understanding and review — pending the contributor's assessment.
- Tools — OpenAI Codex (GPT-6), Lean 4.36.0 and Mathlib v4.36.0.

## Proposed provenance statement

{author} selected the problem and directed the project.
OpenAI Codex developed the proof, drafted the manuscript, wrote the Lean
formalization and ran the build checks.

## Author comments (use only once the link is public)

The Lean formalization and verification instructions are available at
https://github.com/{REPO}/tree/{sha}/{PROJECT}

For every positive even n, a fixed network on n wires separates the
lower and upper halves of any input over any linear order. The network
uses at most n log₂ n + Cn comparators for an absolute constant C.

The comparison covers {targets(sha)}.

## Before submitting

Upload only hexagon.zip. Check the compiled manuscript, references and
disclosures. Review distribution rights and choose a license.
The contributor must decide whether to affirm each responsibility.

- [ ] I have no reason to believe the paper is incorrect.
- [ ] I believe the paper is of interest to the mathematical community.
- [ ] I have made a good faith effort to cite prior work accurately.
"""


def prepare(revision):
    common.prepare(ROOT, PROJECT, SLUG, revision, git, hexagon_notes)


def badges(palomar=None, version=None, hexagon=None):
    common.badges(ROOT, PROJECT, SLUG, palomar, version, hexagon)


def main():
    common.main(__doc__, prepare, badges)


if __name__ == "__main__":
    main()
