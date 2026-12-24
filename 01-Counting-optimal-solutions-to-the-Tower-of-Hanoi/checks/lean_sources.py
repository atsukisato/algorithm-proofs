"""Sanity checks for the local source tree before compilation and kernel replay."""

import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1] / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    targets = config["theorem_names"]
    if not targets or len(targets) != len(set(targets)):
        raise ValueError("Expected a nonempty list of distinct comparison targets")
    if set(config["permitted_axioms"]) != ALLOWED:
        raise ValueError("Unexpected permitted axioms in comparator.json")
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", audit, re.MULTILINE)
    if len(set(names)) != len(names) or not set(targets).issubset(names):
        raise ValueError("Missing or duplicate declarations in Audit.lean")
    # The solution uses one namespace and a single declaration per header.
    # Keep the replay list in sync when adding a new module or theorem.
    solution = [ROOT / "Solution.lean", *sorted((ROOT / "Hanoi").glob("*.lean"))]
    public = {
        "Hanoi." + name
        for path in solution
        for name in re.findall(r"^(?:public )?theorem (\S+)", path.read_text(encoding="utf-8"),
                               re.MULTILINE)
    }
    if public != set(names):
        raise ValueError(f"Audit.lean needs an update for {sorted(public ^ set(names))}")
    sources = [p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts]
    # Reject placeholders even in a private, unused declaration. This is a
    # conservative text check. The exported dependencies are checked by Lake.
    forbidden = re.compile(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|axiom)\b")
    for path in sources:
        content = path.read_bytes()
        lines = content.decode("utf-8").splitlines()
        if path.is_symlink() or not lines or lines[0] != "module" or len(lines) > 10_000:
            raise ValueError(f"Check module header, file type and length of {path}")
        if path.name == "Challenge.lean" and (len(lines) > 1000 or len(content) > 100 * 1024):
            raise ValueError("Challenge.lean exceeds the submission size limits")
        for position, line in enumerate(lines, 1):
            match = forbidden.search(line)
            if match:
                raise ValueError(f"{path}:{position} contains {match.group()}")
    print(f"Checked {len(sources)} Lean sources, {len(targets)} targets "
          f"and {len(names)} audit entries.")


if __name__ == "__main__":
    check()
