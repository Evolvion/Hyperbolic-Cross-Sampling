#!/usr/bin/env python3
"""Build the complete article and check its numbering, references and bibliography."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
PDF = "Hyperbolic-Cross-Sampling.pdf"
ERRORS = re.compile(
    r"Overfull \\[hv]box|Missing character|undefined references|"
    r"(?:Citation|Reference).*undefined|multiply defined|Font shape .* undefined|"
    r"Token not allowed in a PDF string|float is stuck|Deferred float stuck|"
    r"Warning--|undefined citations|float too large|floats lost|"
    r"destination.*same identifier|undefined control sequence|Package amsmath Warning",
    re.IGNORECASE)
LABEL = re.compile(r"^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}", re.M)


def markers(work):
    """Read the actual REVTeX numbers for main text and appendices."""
    aux = (work / "article.aux").read_text()
    entries = LABEL.findall(aux)
    labels = {key: (no, int(page)) for key, no, page in entries}
    cites = {key: int(n) for key, n in re.findall(r"^\\bibcite\{([^}]+)\}\{\{(\d+)", aux, re.M)}
    if "LastPage" not in labels or len(entries) != len(labels) or not cites:
        raise ValueError("Check page count, duplicate labels and bibliography")
    if sorted(cites.values()) != list(range(1, len(cites)+1)):
        raise ValueError("Check bibliography numbering")
    section = appendix = 0
    prefix = ""
    counts = {"equation": 0, "theorem": 0}
    for key, number, page in entries:
        if key.startswith(("sec:", "app:")):
            if number.isalpha():
                prefix = chr(ord("A") + appendix)
                appendix += 1
                counts = dict.fromkeys(counts, 0)
                expected = prefix
            else:
                section += 1
                expected = str(section)
                if appendix:
                    raise ValueError("Unexpected numbered section after appendices")
        elif key.startswith(("eq:", "th:", "lem:", "cor:", "prop:")):
            kind = "equation" if key.startswith("eq:") else "theorem"
            counts[kind] += 1
            expected = prefix + str(counts[kind])
        else:
            continue
        if number != expected or not 1 <= int(page) <= labels["LastPage"][1]:
            raise ValueError(f"{key} labelled {number} on page {page}, expected {expected}")
    if (section, appendix) != (9, 2):
        raise ValueError(f"Expected 9 sections and 2 appendices, found {section} and {appendix}")
    return labels, cites


@contextmanager
def compiled(offline):
    if not shutil.which("tectonic"):
        raise SystemExit("Install Tectonic to build the paper.")
    with TemporaryDirectory(prefix="hyperbolic-cross-") as directory:
        work = Path(directory)
        for suffix in ("*.tex", "*.bib", "*.pdf"):
            for src in PAPER.glob(suffix):
                shutil.copyfile(src, work / src.name)
        command = ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates"]
        if offline:
            command.append("--only-cached")
        bibliography = set(re.findall(r"^@(?!CONTROL)\w+\{([^,]+),",
                                     (work / "refs.bib").read_text(), re.M))
        result = subprocess.run(command + ["article.tex"], cwd=work, text=True,
                                env=dict(os.environ, SOURCE_DATE_EPOCH="1798675200"),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout)
        logs = "\n".join((work / f"article.{suffix}").read_text(errors="replace")
                         for suffix in ("log", "blg"))
        issues = [line for line in logs.splitlines() if ERRORS.search(line)]
        if issues:
            raise SystemExit("Typesetting errors\n" + "\n".join(issues))
        labels, cites = markers(work)
        if bibliography != cites.keys():
            raise ValueError(f"Bibliography mismatch: {bibliography ^ cites.keys()}")
        print(f"Article: {labels['LastPage'][1]} pages and {len(cites)} references.")
        yield work


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached Tectonic resources")
    parser.add_argument("--check", action="store_true", help="compare the PDF without writing")
    args = parser.parse_args()
    with compiled(args.offline) as work:
        src, target = work / "article.pdf", ROOT / PDF
        if args.check:
            if not target.is_file() or src.read_bytes() != target.read_bytes():
                raise SystemExit(f"{PDF} differs from the clean build")
            print("Matched", PDF)
        else:
            shutil.copyfile(src, target)
            print("Built", PDF)


if __name__ == "__main__":
    main()
