"""Test project 04 worksheets, snapshot selection and badges entirely offline."""

import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from scripts import reversals_release as release

SHA = "a" * 40
TITLE = "Sorting by length-weighted reversals for all exponents"
SOURCE = (
    "pdftitle={" + TITLE + "},pdfauthor={Atsuki Sato}\n"
    r"\begin{abstract}A reversal of length $\ell$ costs $\ell^\alpha$.\end{abstract}"
).encode()
CONFIG = SHA + ":" + release.PROJECT + "/lean/comparator.json"


class ReleaseTests(unittest.TestCase):
    def test_worksheet_reads_targets_from_the_requested_revision(self):
        config = {"theorem_names": ["Reversals.first", "Reversals.second"]}
        with patch.object(release, "git", return_value=json.dumps(config).encode()) as git:
            notes = release.hexagon_notes(SOURCE.decode(), SHA)
        git.assert_called_once_with("show", CONFIG)
        self.assertIn(TITLE, notes)
        self.assertIn("Atsuki Sato", notes)
        self.assertIn(r"$\ell^\alpha$", notes)
        self.assertIn("`Reversals.first`, `Reversals.second`", notes)
        self.assertIn("pending the contributor's assessment", notes)
        self.assertEqual(notes.count("- [ ]"), 3)
        self.assertNotIn("- [x]", notes)

    def test_rejects_empty_or_malformed_targets(self):
        for invalid in ([], "", [None], [" "], "Reversals.first"):
            data = json.dumps({"theorem_names": invalid}).encode()
            with self.subTest(invalid=invalid), patch.object(release, "git", return_value=data):
                with self.assertRaises(ValueError):
                    release.targets(SHA)

    def test_prepare_uses_one_commit_for_both_services(self):
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, "w") as z:
            z.writestr("main.tex", SOURCE)
        lean = release.PROJECT + "/lean"
        paper = SHA + ":" + release.PROJECT + "/paper"
        responses = {
            ("rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"): (SHA + "\n").encode(),
            ("cat-file", "-e", CONFIG): b"",
            ("cat-file", "-e", SHA + ":" + lean + "/formalization.yaml"): b"",
            ("show", CONFIG): b'{"theorem_names":["Reversals.test_target"]}',
            ("archive", "--format=zip", paper, "main.tex"): archive.getvalue(),
            ("show", paper + "/build.sh"): b"cp main.tex main.pdf\n",
            ("show", paper + "/main.pdf"): SOURCE,
        }
        with tempfile.TemporaryDirectory() as tmp, patch.object(release, "ROOT", Path(tmp)):
            with patch.object(release, "git", side_effect=lambda *args: responses.pop(args)), \
                    patch("builtins.print"):
                release.prepare("HEAD")
            self.assertFalse(responses)
            out = Path(tmp) / ".local" / "reversals" / SHA
            self.assertEqual((out / "hexagon.zip").read_bytes(), archive.getvalue())
            self.assertEqual((out / "preview.pdf").read_bytes(), SOURCE)
            notes = (out / "hexagon.md").read_text(encoding="utf-8")
            self.assertIn("/tree/" + SHA + "/" + release.PROJECT, notes)
            self.assertIn("`Reversals.test_target`", notes)
            self.assertEqual(json.loads((out / "palomar.json").read_text()), {
                "repository": "atsukisato/algorithm-proofs",
                "commit": SHA,
                "project_path": lean,
                "comparator_config_path": lean + "/comparator.json",
                "formalization_metadata_path": lean + "/formalization.yaml",
            })

    def test_badges_validate_both_documents_and_preserve_other_projects(self):
        other = "<!-- hanoi-badges -->\n[![Palomar](old)](old)\n<!-- /hanoi-badges -->\n"
        block = ("<!-- reversals-badges -->\n[![Lean verified](lean)](lean)\n"
                 "[![Palomar](pending)](pending)\n[![Hexagon](pending)](pending)\n"
                 "<!-- /reversals-badges -->\n")
        with tempfile.TemporaryDirectory() as tmp, patch.object(release, "ROOT", Path(tmp)):
            index = release.ROOT / "README.md"
            project = release.ROOT / release.PROJECT / "README.md"
            project.parent.mkdir()
            index.write_text(other + block)
            project.write_text(block * 2)
            with self.assertRaises(ValueError):
                release.badges(hexagon="9912.12345v1")
            self.assertEqual(index.read_text(), other + block)
            project.write_text(block)
            release.badges(hexagon="9912.12345v1")
            release.badges(palomar="PALOMAR-2099-12-31-123456", version=2)
            updated = project.read_text()
            self.assertEqual(index.read_text(), other + updated)
            self.assertIn("https://hexagonmath.org/9912.12345v1", updated)
            self.assertIn("id=PALOMAR-2099-12-31-123456&version=2", updated)
            self.assertIn("[![Lean verified](lean)](lean)", updated)
