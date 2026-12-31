# HyperbolicCross in Lean 4

[Paper](../Hyperbolic-Cross-Sampling.pdf) · [Annotated article](../letter.html) · [Proof explorer](../lean.html) · [Coverage by result](COVERAGE.md) · [Library](HyperbolicCross.lean) · [Audit](Audit.lean)

The library proves all 13 numbered results. The [coverage map](COVERAGE.md) also locates the 39 numbered equations and additional conclusions, including the identity for deterministic recovery. It identifies which displayed formulas are definitions, intermediate steps or consequences of more general statements.

## Where to start

| Question | Lean source | What to check |
| --- | --- | --- |
| What is the function space? | [Atoms](HyperbolicCross/Atoms.lean) · [Phase](HyperbolicCross/Phase.lean) | The complex span of characters with bounded product cost, and the equivalence of real and complex data bounds. |
| What happens when sampling fails? | [OptimalLoss](HyperbolicCross/OptimalLoss.lean) · [Recovery](HyperbolicCross/Recovery.lean) | The sampling infimum can be infinite. The exceptional-set constant is attained for every admissible b. |
| How does the loss depend on the sample count? | [OptimalSampling](HyperbolicCross/OptimalSampling.lean) · [OptimalPower](HyperbolicCross/OptimalPower.lean) | The lower bound, the range of its converse, the two fixed-power laws and both boundedness criteria. |
| What supplies the upper volume estimate? | [VolumeLaw](HyperbolicCross/VolumeLaw.lean) · [KernelLocal](HyperbolicCross/KernelLocal.lean) · [Resolvent](HyperbolicCross/Resolvent.lean) | The short, local and crude estimates are supplied by concrete kernels and unconditional mean-square propagation. |
| Where do the one-dimensional inequalities come from? | [CircleSmall](HyperbolicCross/CircleSmall.lean) · [CircleLarge](HyperbolicCross/CircleLarge.lean) | Polynomial growth and the Poisson formula for a small exceptional set, and interpolation at quantile nodes for any positive observed mass. |
| Where is the final bound on the least constant? | [Optimal](HyperbolicCross/Optimal.lean) | The two-sided estimate for all 0 < b < 1 and divergence above the transition scale. |
| Is the moment estimate uniform? | [OptimalMoment](HyperbolicCross/OptimalMoment.lean) · [KernelResults](HyperbolicCross/KernelResults.lean) | The supremum over nonzero inputs is bounded using a universal inequality and an explicit witness for each real q ≥ 1. |

## Reproduce the verification

From this directory use Git, Python 3.9 or later and the Lean toolchain selected by [lean-toolchain](lean-toolchain). For a clean checkout, prepare the dependencies once with `lake exe cache get`. [lake-manifest.json](lake-manifest.json) pins nine dependency revisions. The Mathlib revision is `c55e6e786f49471c72fbddbec5415808896aec1e`.

Run the offline check with the compiled dependencies in place.

```sh
python3 -B replay.py -j 2
```

An existing dependency cache may be supplied with `--packages /path/to/lean/.lake/packages`. The checker reads the checkouts and compiled dependencies from that location. Pass `--prefix /path/to/lean-toolchain` for a toolchain installed outside the standard elan directory. Use `-j 1` to reduce memory use.

1. [replay.py](replay.py) checks the selected toolchain version and dependency revisions. It inventories the project statements and rejects proof placeholders and unsafe shortcuts.
2. Lean recompiles every project module in a fresh temporary directory with warnings treated as errors. Existing object files for this project are excluded from the search path.
3. [Audit.lean](Audit.lean) checks every declaration, including private and generated ones. It rejects project axioms and unsafe declarations. The only allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.
4. The script compares the source inventory with the imported declarations. It then invokes `leanchecker` and requires the replayed modules to equal the full project inventory.

The trusted inputs include Lean and the installed dependency objects. The replay builds this project's own modules from source. It does not rebuild all of Mathlib.

## Check the paper correspondence

With Tectonic and its resources installed, run the following command here.

```sh
python3 -B paper_map.py --offline --check
```

This rebuilds the PDF, compares it byte for byte with the supplied copy, reads its actual theorem and equation numbers, and checks every target against the public declaration inventory. When preparing a changed article, omit `--check` to refresh [COVERAGE.md](COVERAGE.md) after building the PDF. Omit `--offline` if Tectonic still needs to fetch its resources.

The index helps a reader compare each formal statement with the intended mathematics. Lean checks the formal derivations. Judging the translation of prose into formal statements and the historical claims requires reading the paper.
