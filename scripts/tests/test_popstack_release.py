"""Exercise release preparation with a simulated fixed Git revision, offline."""

import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from scripts import popstack_release as release

SHA = "a" * 40
SOURCE = (release.ROOT / release.PROJECT / "paper" / "main.tex").read_bytes()


class WorksheetTests(unittest.TestCase):
    def test_standalone_abstract_and_pending_disclosures(self):
        notes = release.hexagon_notes(SOURCE.decode(), SHA)
        self.assertIn("A proof of Defant's conjecture on pop-stack sorting", notes)
        self.assertIn("Atsuki Sato", notes)
        self.assertIn("We prove Defant's conjecture", notes)
        for bound in ("0.500", "0.503", "0.600", "1"):
            self.assertIn(f"${bound}$", notes)
        self.assertIn("PopStack.defant_conjecture", notes)
        self.assertNotIn(r"\bits", notes)
        self.assertNotIn(r"\eps", notes)
        self.assertIn("PopStack.finite_bounds", notes)
        self.assertIn("PopStack.pivot_criterion", notes)
        self.assertIn("PopStack.main_theorem", notes)
        self.assertIn("PopStack.convergence", notes)
        self.assertIn("Mathlib", notes)
        self.assertIn("pending the contributor's assessment", notes)
        self.assertNotIn("I have checked", notes)
        self.assertEqual(notes.count("- [ ]"), 3)
        self.assertNotIn("- [x]", notes)

    def test_prepare_uses_one_commit_for_both_services(self):
        # The working tree is empty. Only the simulated Git snapshot has a paper.
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as z:
            z.writestr("main.tex", SOURCE)
        lean = release.PROJECT + "/lean"
        paper = SHA + ":" + release.PROJECT + "/paper"
        responses = {
            ("rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"): (SHA + "\n").encode(),
            ("cat-file", "-e", SHA + ":" + lean + "/comparator.json"): b"",
            ("cat-file", "-e", SHA + ":" + lean + "/formalization.yaml"): b"",
            ("archive", "--format=zip", paper, "main.tex"): data.getvalue(),
            ("show", paper + "/build.sh"): b"cp main.tex main.pdf\n",
            ("show", paper + "/main.pdf"): SOURCE,
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with patch.object(release, "ROOT", root), patch.object(
                release, "git", side_effect=lambda *args: responses.pop(args)
            ), patch("builtins.print"):
                release.prepare("HEAD")
            self.assertFalse(responses)
            out = root / ".local" / "popstack" / SHA
            self.assertEqual((out / "hexagon.zip").read_bytes(), data.getvalue())
            self.assertEqual((out / "preview.pdf").read_bytes(), SOURCE)
            self.assertIn("/tree/" + SHA + "/" + release.PROJECT,
                          (out / "hexagon.md").read_text(encoding="utf-8"))
            self.assertEqual(json.loads((out / "palomar.json").read_text()), {
                "repository": "atsukisato/algorithm-proofs",
                "commit": SHA,
                "project_path": lean,
                "comparator_config_path": lean + "/comparator.json",
                "formalization_metadata_path": lean + "/formalization.yaml",
            })


class BadgeTests(unittest.TestCase):
    def test_only_popstack_block_changes_after_both_files_validate(self):
        other = "<!-- hanoi-badges -->\n[![Palomar](old)](old)\n<!-- /hanoi-badges -->\n"
        block = ("<!-- popstack-badges -->\n[![Lean verified](lean)](lean)\n"
                 "[![Palomar](pending)](pending)\n[![Hexagon](pending)](pending)\n"
                 "<!-- /popstack-badges -->\n")
        with tempfile.TemporaryDirectory() as tmp, patch.object(release, "ROOT", Path(tmp)):
            index = release.ROOT / "README.md"
            paper = release.ROOT / release.PROJECT / "README.md"
            paper.parent.mkdir()
            index.write_text(other + block)
            paper.write_text(block * 2)
            with self.assertRaises(ValueError):
                release.badges(hexagon="9912.12345v1")
            self.assertEqual(index.read_text(), other + block)
            paper.write_text(block)
            release.badges(hexagon="9912.12345v1")
            release.badges(palomar="PALOMAR-2099-12-31-123456", version=2)
            updated = paper.read_text()
            self.assertEqual(index.read_text(), other + updated)
            self.assertIn("https://hexagonmath.org/9912.12345v1", updated)
            self.assertIn("id=PALOMAR-2099-12-31-123456&version=2", updated)
            self.assertIn("[![Lean verified](lean)](lean)", updated)
