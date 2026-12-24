"""Check the submission worksheet and README updater without network access."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import hanoi_release as release


class WorksheetTests(unittest.TestCase):
    def test_paper_fields_and_unchecked_responsibilities(self):
        paper = release.ROOT / release.PROJECT / "paper" / "main.tex"
        source = paper.read_text(encoding="utf-8")
        notes = release.hexagon_notes(source, "a" * 40)
        self.assertIn("Counting optimal solutions to the Tower of Hanoi", notes)
        self.assertIn("Atsuki Sato", notes)
        self.assertIn(r"two fixed pegs? For each fixed number of pegs $p\ge4$", notes)
        self.assertIn("/tree/" + "a" * 40 + "/" + release.PROJECT, notes)
        self.assertEqual(notes.count("- [ ]"), 3)
        self.assertNotIn("- [x]", notes)

    def test_missing_metadata(self):
        with self.assertRaises(ValueError):
            release.hexagon_notes("", "b" * 40)


class BadgeTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.paths = [root / "README.md", root / release.PROJECT / "README.md"]
        for path in self.paths:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes((release.ROOT / path.relative_to(root)).read_bytes())
        scope = patch.object(release, "ROOT", root)
        scope.start()
        self.addCleanup(scope.stop)

    def test_separate_updates_and_repeat(self):
        release.badges(palomar="PALOMAR-2099-12-31-123456", version=2)
        release.badges(hexagon="9912.12345v1")
        before = [path.read_bytes() for path in self.paths]
        release.badges(hexagon="9912.12345v1")
        for path, old in zip(self.paths, before):
            self.assertEqual(path.read_bytes(), old)
            data = path.read_text(encoding="utf-8")
            self.assertIn("id=PALOMAR-2099-12-31-123456&version=2", data)
            self.assertIn("https://hexagonmath.org/9912.12345v1", data)
            self.assertIn("[![Lean ", data)

    def test_invalid_input_leaves_both_unchanged(self):
        before = [path.read_bytes() for path in self.paths]
        for args in ({}, {"version": 1}, {"palomar": "new", "version": 1},
                     {"hexagon": "9912.12345"}, {"hexagon": "9912.12345v1](/)"}):
            with self.assertRaises(ValueError):
                release.badges(**args)
        self.assertEqual([path.read_bytes() for path in self.paths], before)

    def test_missing_block_does_not_partially_update(self):
        first, second = self.paths
        before = first.read_bytes()
        second.write_text("Missing badge block")
        with self.assertRaises(ValueError):
            release.badges(hexagon="9912.12345v1")
        self.assertEqual(first.read_bytes(), before)
