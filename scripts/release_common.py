"""Offline submission preparation for self-contained papers and Lean proofs."""

import argparse
import io
import json
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
REPO = "atsukisato/algorithm-proofs"


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root)


def paper_fields(source):
    """Read the PDF metadata and normalize line breaks in the TeX abstract."""
    title = re.search(r"pdftitle=\{([^{}]+)\}", source)
    author = re.search(r"pdfauthor=\{([^{}]+)\}", source)
    abstract = re.search(r"\\begin\{abstract\}(.+?)\\end\{abstract\}", source, re.S)
    if not (title and author and abstract and abstract[1].strip()):
        raise ValueError("Check PDF metadata and the abstract in main.tex")
    return title[1], author[1], " ".join(abstract[1].split())


def prepare(root, project, slug, revision, git, hexagon_notes):
    sha = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    lean = project + "/lean"
    form = {
        "repository": REPO,
        "commit": sha,
        "project_path": lean,
        "comparator_config_path": lean + "/comparator.json",
        "formalization_metadata_path": lean + "/formalization.yaml",
    }
    for key in ("comparator_config_path", "formalization_metadata_path"):
        git("cat-file", "-e", sha + ":" + form[key])

    paper = sha + ":" + project + "/paper"
    archive = git("archive", "--format=zip", paper, "main.tex")
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        if z.namelist() != ["main.tex"]:
            raise ValueError("Expected one self-contained main.tex")
        source = z.read("main.tex")
    notes = hexagon_notes(source.decode("utf-8"), sha)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "main.tex").write_bytes(source)
        (work / "build.sh").write_bytes(git("show", paper + "/build.sh"))
        subprocess.run(["sh", "build.sh"], cwd=work, check=True)
        pdf = (work / "main.pdf").read_bytes()
    if pdf != git("show", paper + "/main.pdf"):
        print("The rebuilt PDF differs from the committed PDF. Compare before uploading.")
    out = root / ".local" / slug / sha
    out.mkdir(parents=True, exist_ok=True)
    (out / "hexagon.zip").write_bytes(archive)
    (out / "hexagon.md").write_text(notes, encoding="utf-8")
    (out / "preview.pdf").write_bytes(pdf)
    (out / "palomar.json").write_text(json.dumps(form, indent=2) + "\n")
    print(f"Prepared {out}")
    print(f"https://github.com/{REPO}/tree/{sha}/{project}")


def badges(root, project, slug, palomar, version, hexagon):
    updates = {}
    if palomar or version is not None:
        if not re.fullmatch(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}", palomar or "", re.ASCII):
            raise ValueError("Expected PALOMAR-YYYY-MM-DD-NNNNNN")
        if version is None or version < 1:
            raise ValueError("Supply the positive --version number for Palomar")
        updates["Palomar"] = (
            f"[![Palomar](https://data.palomar-registry.org/badges/{palomar}.svg)]"
            f"(https://palomar-registry.org/entry.html?id={palomar}&version={version})"
        )
    if hexagon is not None:
        if not re.fullmatch(r"\d{2}(0[1-9]|1[0-2])\.\d{5}v[1-9]\d*", hexagon, re.ASCII):
            raise ValueError("Expected a versioned Hexagon identifier YYMM.NNNNNvN")
        updates["Hexagon"] = (
            f"[![Hexagon {hexagon}](https://img.shields.io/badge/Hexagon-{hexagon}-285ea8)]"
            f"(https://hexagonmath.org/{hexagon})"
        )
    if not updates:
        raise ValueError("Supply at least one published identifier")

    # Check both blocks before writing either file. Leave the other service intact.
    edits = {}
    for path in (root / "README.md", root / project / "README.md"):
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        opening = f"<!-- {slug}-badges -->\n"
        closing = f"<!-- /{slug}-badges -->\n"
        if lines.count(opening) != 1 or lines.count(closing) != 1:
            raise ValueError(f"Expected one {slug} badge block in {path}")
        start = lines.index(opening)
        end = lines.index(closing, start)
        for name, value in updates.items():
            matches = [i for i in range(start, end) if lines[i].startswith(f"[![{name}")]
            if len(matches) != 1:
                raise ValueError(f"Expected one {name} badge in {path}")
            lines[matches[0]] = value + "\n"
        edits[path] = "".join(lines)
    for path, text in edits.items():
        path.write_text(text, encoding="utf-8")


def main(description, prepare, badges):
    parser = argparse.ArgumentParser(description=description)
    commands = parser.add_subparsers(required=True, dest="command")
    prep = commands.add_parser("prepare", help="Build the paper from a trusted Git commit")
    prep.add_argument("--revision", default="HEAD")
    update = commands.add_parser("badges", help="Link the public records in both READMEs")
    update.add_argument("--palomar")
    update.add_argument("--version", type=int)
    update.add_argument("--hexagon")
    args = parser.parse_args()
    try:
        if args.command == "prepare":
            prepare(args.revision)
        else:
            badges(args.palomar, args.version, args.hexagon)
    except (ValueError, subprocess.CalledProcessError, OSError) as exc:
        parser.error(str(exc))
