"""Build the offline proof index from the same inventory as the Lean replay."""
from collections import defaultdict
from html import escape as esc
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "lean"))
import paper_map
import replay

# Each source module belongs to one reading route. Direct links to a theorem
# or equation come from paper_map, independently of this broad classification.
GROUPS = [
    ("sec-intro", "Optimal losses",
     "OptimalSampling OptimalPower Optimal OptimalLoss Main Power Phase"),
    ("sec-context", "Dimension and comparison",
     "Dimension DimensionCount DimensionSpace PrescribedTransfer Transfer"),
    ("sec-weights", "Weighting peaks",
     "OptimalFinite FiniteObstruction Weighting"),
    ("sec-shapes", "Separated shapes",
     "Atoms Shapes Parameters Lower MissingLower VolumeLower Exponential"),
    ("sec-sampling", "Sampling and recovery",
     "Upper UpperGrid Slices UpperParameters LogUpper Design Prescribed Recovery RecoveryTree RecoveryExtension"),
    ("sec-kernels", "Reproducing kernels",
     "KernelPolynomial KernelAction KernelNorm KernelSimplex KernelScale KernelDifference KernelSymbol "
     "KernelFine KernelResults LocalShort MomentUpperDefs"),
    ("sec-local", "Local moments",
     "LocalSup LocalDefs LocalGain LocalBands Bands LocalSplit"),
    ("sec-propagation", "Mean-square propagation",
     "Resolvent MeanSquare EnergyDefs EnergyFourier EnergyAxes EnergyProduct EnergyStep EnergyProjection "
     "Fourth FourthCount FourthDefs FourthProduct FourthSum Propagation PropagationStep "
     "CircleSmall CirclePolynomial SmallGrowth SmallPoisson"),
    ("sec-volume", "Missing volume",
     "VolumeLaw VolumeUpper VolumeUpperDefs VolumeUpperBasic VolumeUpperLocal VolumeUpperScales VolumeUpperTail "
     "LocalScalar LocalSparse LocalSparseOverlap Sparse Greedy Packing Absorption KernelLocal KernelSelection "
     "CircleLarge LargeChords LargeInterpolation LargeQuantiles Slicing"),
    ("app-moments", "Uniform moments",
     "OptimalMoment MomentLower MomentLowerGrid MomentLowerSampling MomentLowerScale MomentUpper "
     "MomentUpperConvolution MomentUpperScale"),
    ("app-verification", "Library imports", "HyperbolicCross"),
]

TITLES = {
    "HyperbolicCross": "All project imports", "MissingLower": "Fixed-power missing-volume obstruction",
    "Parameters": "Parameters for the sampling grid", "Shapes": "Spacing and geometric row sums",
    "UpperParameters": "Radix and depth at a fixed power", "VolumeLower": "Variable missing volumes",
    "Weighting": "Weighting the overlaps of a finite family",
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def slug(label):
    return label.replace(":", "-")


def data_json(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")


def fill(template, **values):
    keys = set(re.findall(r"@@([A-Z]+)@@", template))
    require(keys == values.keys(), f"Template keys differ: {keys ^ values.keys()}")
    return re.sub(r"@@([A-Z]+)@@", lambda m: str(values[m[1]]), template)


class Library:
    def __init__(self, markers):
        labels, _ = markers
        loc = {}
        graph, inventory = replay.project(loc)
        self.modules, self.target, self.sections = {}, {}, {}
        self.associations = defaultdict(list)
        self.labels, self.primary = {}, []
        self.line_count = 0
        prefix = replay.PROJECT + "."
        short = lambda name: name.removeprefix(prefix)
        paths = {short(key): key.replace(".", "/") + ".lean" for key in graph}
        self.proofs = {short(key): (Path(path).stem, line) for key, (path, line) in loc.items()}
        require(len(self.proofs) == len(inventory) == len(loc), "Lean declaration count mismatch")
        for idx, (section, title, names) in enumerate(GROUPS):
            self.sections[section] = title
            for tag in names.split():
                require(tag not in self.modules and tag in paths, "Unknown or duplicate module " + tag)
                path = "lean/" + paths[tag]
                src = (ROOT / path).read_text()
                doc = re.search(r"/-!\s*(.*?)\s*-/", src, re.S)
                note = doc[1].strip() if doc else "Import all mathematical modules into a single library."
                if note.startswith("# "):
                    heading, _, note = note[2:].partition("\n")
                else:
                    heading = TITLES[tag]
                decl = {name: line for name, (m, line) in self.proofs.items() if m == tag}
                lines = src.splitlines()
                self.line_count += len(lines)
                for name, line in decl.items():
                    hit = re.search(r"(?:theorem|lemma)\s+(\S+)", lines[line-1])
                    require(hit and (name == hit[1] or name.endswith("."+hit[1])),
                            f"Check source mapping for {tag} {name} {line}")
                key = str(Path(paths[tag]).with_suffix("")).replace("/", ".")
                self.modules[tag] = dict(title=heading.strip(), path=path, topic=section,
                                         note=" ".join(note.split()), source=src, lines=len(lines),
                                         proofs=decl, imports=[short(k) for k in graph[key]])
        require(self.modules.keys() == paths.keys(), "Unclassified modules " + str(paths.keys()-self.modules.keys()))
        require(not self.modules.keys() & self.proofs.keys(), "Ambiguous Lean anchor")
        numbered = {slug(k) for k in labels if k.partition(":")[0] in {*paper_map.KINDS, "eq"}}

        def register(keys, title, note, names):
            for k in keys.split():
                key = slug(k)
                require(key not in self.labels, "Repeated paper key " + key)
                kind = k.partition(":")[0]
                no, page = labels[k]
                label = "Equation ("+no+")" if kind == "eq" else paper_map.KINDS[kind]+" "+no
                self.labels[key] = dict(label=label, title=title, note=note, page=page, names=names.split())
                for name in names.split():
                    require(name in self.proofs, "Missing proof " + name)
                    self.associations[name].append(key)
                if kind != "eq":
                    self.primary.append(key)

        for row in paper_map.MAIN:
            register(*row)
        for group, items in paper_map.ROUTES:
            for keys, note, names in items:
                register(keys, group.split(" · ")[-1], note, names)
        require(numbered == self.labels.keys(), "Missing or extra equations and theorems")

    def add_context(self, article):
        """Add the named passages and worked steps outside the numbered statements."""
        for key, topic in article.topics.items():
            if key in self.labels:
                self.labels[key]["title"] = topic["title"]
                self.labels[key]["explanation"] = topic["note"]
                continue
            # A broad section label is used for navigation, never as an assertion
            # that every theorem in the module proves the whole section.
            if key not in article.data or key in {"abstract", "fig-peaks"}:
                continue
            item = article.data[key]
            names = [name for name in topic["targets"] if name in self.proofs]
            if not names:
                continue
            self.labels[key] = dict(label=item["label"], title=topic["title"],
                                     explanation=topic["note"], note=topic["note"], names=names,
                                     page=item["page"] if item["exact"] else None)
            for name in names:
                self.associations[name].append(key)

    def supports(self, dest):
        if dest in self.modules or dest in self.proofs or dest in {"replay", "scope"}:
            return True
        match = re.fullmatch(r"([a-zA-Z0-9]+)-L(\d+)", dest)
        return bool(match and match[1] in self.modules and
                    1 <= int(match[2]) <= self.modules[match[1]]["lines"])

    def render(self, header, pdf):
        options, fallback = [], []
        for key in self.primary:
            item = self.labels[key]
            name = item["names"][0]
            options.append(f'<option value="{name}">{esc(item["label"])} · {esc(item["title"])}</option>')
            tag, line = self.proofs[name]
            path = self.modules[tag]["path"]
            fallback.append(f'<li><a href="letter.html#{key}">{item["label"]}</a> · '
                            f'<a href="{path}">{esc(name)} (line {line})</a></li>')
        groups = [f'<option value="{tag}">{esc(title)}</option>' for tag, title in self.sections.items()]
        data = dict(modules=self.modules, groups=self.sections, paper=self.labels,
                    links=self.associations, root=replay.PROJECT, pdf=pdf)
        return fill((HERE/"explorer.template").read_text(), HEADER=header, MAP=data_json(data),
                    CHOICES="\n".join(options), GROUPS="\n".join(groups), COUNT=len(self.proofs),
                    MODULES=len(self.modules), RESULTS=len(self.primary), FALLBACK="\n".join(fallback),
                    VERSION=esc(replay.PIN.split(":v")[-1]))
