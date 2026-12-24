"""Start one numbered project locally. Does not run Git, Lake, or TeX."""

import argparse
from pathlib import Path
import re
from shutil import copymode


ROOT = Path(__file__).resolve().parents[1]
TEMPLATES = ROOT / "templates"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("title", help="project title, e.g. 'Faster range queries'")
    parser.add_argument("--slug", help="short English directory name, without number")
    parser.add_argument("--paper", action="store_true", help="include a pdfLaTeX manuscript")
    parser.add_argument("--lean", action="store_true", help="include a Lean demo to replace")
    args = parser.parse_args()
    title = args.title.strip()
    if not title or not title.isprintable():
        parser.error("Use a nonempty, single-line title.")
    slug = args.slug if args.slug is not None else "-".join(title.split())
    if not re.fullmatch(r"[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*", slug):
        parser.error("Supply --slug using English letters, digits and single hyphens.")

    used = [int(m[1]) for p in ROOT.iterdir() if (m := re.match(r"^(\d+)-", p.name))]
    target = ROOT / f"{max(used, default=0) + 1:02d}-{slug}"
    sources = [TEMPLATES / "README.md.in"]
    links = []
    if args.paper:
        sources.extend((TEMPLATES / "paper").glob("*.in"))
        links.append("[Paper](paper/main.pdf) · [TeX](paper/main.tex)")
    if args.lean:
        sources.extend((TEMPLATES / "lean").glob("*.in"))
        links.append("[Lean and verification instructions](lean/README.md)")

    # Keep math or special characters out of TeX until manually typeset.
    tex_title = title if re.fullmatch(r"[a-zA-Z0-9 .,():-]+", title) else "TODO: Paper title"
    target.mkdir()  # Never merge into an existing directory.
    for src in sources:
        dest = target / src.relative_to(TEMPLATES).with_suffix("")
        dest.parent.mkdir(exist_ok=True)
        body = src.read_text(encoding="utf-8")
        body = body.replace("{{links}}\n\n", " · ".join(links) + "\n\n" if links else "")
        body = body.replace("{{tex_title}}", tex_title).replace("{{title}}", title)
        dest.write_text(body, encoding="utf-8")
        copymode(src, dest)
    print(target.name)


if __name__ == "__main__":
    main()
