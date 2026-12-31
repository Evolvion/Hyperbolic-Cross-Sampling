#!/usr/bin/env python3
"""Offline, from-source compilation, declaration audit and kernel replay.

Run after installing the pinned Lake dependencies and their compiled objects.
This check never uses build products from this project's library.
"""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROJECT = "HyperbolicCross"
PIN = (ROOT / "lean-toolchain").read_text().strip()
ELAN_NAME = PIN.replace("/", "--").replace(":", "---")
ELAN_HOME = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
BANNED = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b|"
                    r"\bset_option\s+(?:warningAsError|linter\.\w+)\s+false")


def without_comments(source):
    """Remove nested Lean block comments and end-of-line comments."""
    depth = 0
    for line in source.splitlines():
        content = []
        i = 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            elif not depth and line.startswith("--", i):
                break
            else:
                if not depth:
                    content.append(line[i])
                i += 1
        yield "".join(content).strip()
    if depth:
        raise ValueError("Unclosed Lean comment")


def project(locations=None):
    """Graph plus a source inventory, independently verified against Audit.lean."""
    graph, statements = {}, set()
    for path in [ROOT / f"{PROJECT}.lean", *sorted((ROOT / PROJECT).rglob("*.lean"))]:
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        graph[name] = []
        ns = []
        for lineno, line in enumerate(without_comments(path.read_text()), 1):
            if BANNED.search(line):
                raise ValueError(f"{path.name}: forbidden proof shortcut or option: {line}")
            if line.startswith("import "):
                mod = line.split()[1]
                if mod.startswith(PROJECT + "."):
                    graph[name].append(mod)
                elif not mod.startswith("Mathlib."):
                    raise ValueError(f"{path.name}: unregistered import {mod}")
            elif line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
                ns.pop()
            elif match := re.match(r"^(?:@\[[^]]+\]\s+)?(?:theorem|lemma)\s+(\S+)", line):
                key = ".".join([*ns, match[1]])
                if key in statements:
                    raise ValueError(f"Duplicate theorem name: {key}")
                statements.add(key)
                if locations is not None:
                    locations[key] = (path.relative_to(ROOT).as_posix(), lineno)
        if ns:
            raise ValueError(f"{path.name}: unclosed namespaces {ns}")
    missing = {m for deps in graph.values() for m in deps} - graph.keys()
    if missing:
        raise ValueError(f"Unknown local imports: {sorted(missing)}")
    if not statements:
        raise ValueError("No theorem statements found")
    return graph, statements


def installed(packages):
    """Check exact dependency revisions without calling Lake or any network service."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    roots = []
    for package in manifest["packages"]:
        source = packages / package["name"]
        if not (source / ".git").exists():
            raise SystemExit(f"Missing checkout {source}. Prepare Lake dependencies.")
        rev = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
        if rev != package["rev"]:
            raise ValueError(f"{package['name']} at {rev}, expected {package['rev']}")
        lib = source / ".lake/build/lib/lean"
        if lib.is_dir():
            roots.append(lib)
    print(f"Checked {len(manifest['packages'])} pinned dependency revisions.", flush=True)
    return roots


def check(tools, work, roots, graph, statements, jobs):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *roots])),
               LEAN_NUM_THREADS="2", PATH=str(tools) + os.pathsep + os.environ.get("PATH", ""))
    lean = [tools / "lean", "-j2", "-DwarningAsError=true", "-R", ROOT]

    def compile_module(module):
        path = Path(*module.split("."))
        obj = (work / path).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        print(f"Checking {module}", flush=True)
        subprocess.run([*lean, "-o", obj, (ROOT / path).with_suffix(".lean")], cwd=work,
                       env=env, check=True)

    order = TopologicalSorter(graph)
    order.prepare()
    ready, running = [], {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(running) < jobs:
                module = ready.pop(0)
                running[pool.submit(compile_module, module)] = module
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                future.result()
                order.done(running.pop(future))

    audit = subprocess.run([*lean, ROOT / "Audit.lean"], cwd=work, env=env,
                           stdout=subprocess.PIPE, text=True)
    if audit.returncode:
        print(audit.stdout)
        audit.check_returncode()
    modules = set(re.findall(r"^MODULE (\S+)$", audit.stdout, re.M))
    checked = set(re.findall(r"^PROOF (\S+)$", audit.stdout, re.M))
    if modules != set(graph):
        raise ValueError(f"Umbrella import mismatch: {sorted(modules ^ set(graph))}")
    if not statements <= checked:
        raise ValueError(f"Missing theorem constants: {sorted(statements - checked)}")
    for line in audit.stdout.splitlines():
        if not line.startswith(("MODULE ", "PROOF ")):
            print(line)
    print(f"Confirmed {len(statements)} named public theorems and lemmas.", flush=True)
    checker = subprocess.run([tools / "leanchecker", "-v", PROJECT], cwd=work, env=env,
                             check=True, stdout=subprocess.PIPE, text=True)
    replayed = set(re.findall(r"^replaying (\S+)$", checker.stdout, re.M))
    if replayed != modules:
        raise ValueError(f"Kernel replay mismatch: {sorted(replayed ^ modules)}")
    print(f"Lean kernel replay passed for all {len(replayed)} project modules.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, default=ELAN_HOME / "toolchains" / ELAN_NAME,
                        help="location of the pinned Lean installation")
    parser.add_argument("-j", "--jobs", type=int, default=2,
                        help="independent compilation jobs (default 2)")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="read-only cache of pinned Lake checkouts and their compiled objects")
    args = parser.parse_args()
    tools = args.prefix.expanduser().resolve() / "bin"
    version = subprocess.check_output([tools / "lean", "--version"], text=True).strip()
    if "version " + PIN.split(":v")[1] + "," not in version:
        raise RuntimeError(f"Expected {PIN}, found {version}")
    print(version, flush=True)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    graph, statements = project()
    with TemporaryDirectory(prefix="hyperbolic-cross-replay-") as directory:
        work = Path(directory).resolve()
        check(tools, work, installed(args.packages.resolve()), graph, statements, args.jobs)


if __name__ == "__main__":
    main()
