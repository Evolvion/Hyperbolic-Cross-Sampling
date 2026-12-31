# Sharp sampling and Remez bounds for hyperbolic-cross polynomials

**Jan Vorel** · [jan.vorel@evolvion.com](mailto:jan.vorel@evolvion.com) · 31 December 2026

[Paper with Appendices A–B](Hyperbolic-Cross-Sampling.pdf) · [Interactive guide](index.html) · [Annotated article](letter.html) · [Lean proof explorer](lean.html) · [LaTeX source](paper/article.tex) · [BibTeX](CITATION.bib)

How many point values control the maximum of a trigonometric polynomial when its coordinate frequencies have bounded product? In fixed dimension $d\ge 2$, the answer depends on how much loss is acceptable. For fixed $0<\eta\le 1$ and sufficiently large $N$, the best loss for $\lfloor N^{1+\eta}\rfloor$ points has order $\eta^{-(d-1)}$. The same order holds when all values are known outside an arbitrary measurable set of volume at most $N^{-1-\eta}$.

## Interactive guide

Open [index.html](index.html) in a browser with the repository folder intact. All three pages work offline. No local server, Lean installation or network connection is required to read them.

| Explore | What to try |
| --- | --- |
| [Five peak shapes](index.html#peaks) | Change the Fejér orders while keeping their product fixed. Compare a single peak with the average of all five. |
| [Frequency cross](index.html#cross) | Change the bandwidth or move the marker to test an integer frequency pair. |
| [Figure 1](index.html#weights) | Place a sample on the 36 × 36 grid. Compare its value and the height retained at the centre after weighting. |
| [Sampling loss](index.html#sampling) | Vary the dimension and the oversampling exponent to see the factor in Corollary 2. |
| [Missing volume](index.html#volume) | Compare three missing sets by volume as the bandwidth grows. |

The grid markers support the arrow keys. The two rate plots show mathematical scales. Hidden constants and starting bandwidths preclude reading off exact optimal losses at finite bandwidth.

In the [annotated article](letter.html), select a passage to see its explanation, original LaTeX lines and related proofs. Use the equation box for a number such as `5` or `A1`. Notes stay in the local browser when storage is available. Export them as Markdown before moving the folder, changing browsers or clearing storage.

The [Lean explorer](lean.html) displays every project module. Search by a name, a statement fragment or a label such as `Theorem 3`. Use the result menu to jump to a declaration, select a line number for a direct link, or expand the module dependencies. For example, [Theorem 3](letter.html#th-volume) leads to [the optimal volume law](lean.html#Optimal.volume_law) and [the divergence statement](lean.html#Optimal.transition_divergence).

## Results and proofs

| Question | Paper | Lean |
| --- | --- | --- |
| What loss is necessary for m samples? | [Theorem 1](Hyperbolic-Cross-Sampling.pdf#page=1) | [Lower bound and matching range](lean/HyperbolicCross/OptimalSampling.lean) |
| When does loss stay bounded? | [Corollary 2](Hyperbolic-Cross-Sampling.pdf#page=1) | [Power laws and missing volumes](lean/HyperbolicCross/OptimalPower.lean) · [Sample counts](lean/HyperbolicCross/OptimalSampling.lean) |
| How much volume may be missing? | [Theorem 3](Hyperbolic-Cross-Sampling.pdf#page=1) | [Least constant and divergence](lean/HyperbolicCross/Optimal.lean) |
| Do adaptive queries reduce the worst-case error? | [Section 5](Hyperbolic-Cross-Sampling.pdf#page=4) | [Deterministic minimax identity](lean/HyperbolicCross/Recovery.lean) |
| How is the missing energy controlled? | [Theorem 10](Hyperbolic-Cross-Sampling.pdf#page=6) | [Mean-square propagation and contraction](lean/HyperbolicCross/Resolvent.lean) |
| Is the moment estimate uniform in q? | [Theorem A1](Hyperbolic-Cross-Sampling.pdf#page=8) | [Supremum over nonzero inputs](lean/HyperbolicCross/OptimalMoment.lean) |

The two lower bounds start from products of Fejér kernels that have different widths but the same centre. The sampling argument adjusts their weights to the prescribed points. For missing sets, the proof estimates the volume where a sum of peaks can be large. [Figure 1](guide/peaks-levels.svg) shows the sum used in Appendix A.

The lower bound in Theorem 1 matches the construction of [Dai and Prymak](https://arxiv.org/abs/2610.07679v1) for $m\ge N(\log N)^{d-1+\kappa}$ with fixed $d$, fixed $\kappa>0$ and sufficiently large $N$. Section 5 gives a recursive proof of the upper bound. The sampling loss at a fixed multiple of the dimension remains open. For exceptional sets the transition scale for loss $O_d((\log N)^{d-1})$ is $(\log\log N)/N$. The sharp transition coefficient remains open.

## Verification

The [proof index](lean/COVERAGE.md) covers 13 numbered results and 39 numbered equations. The clean kernel replay checked 98 project modules, including the umbrella import, and the axiom audit covered 1,577 declarations. Of these, 717 are explicitly named public theorems and lemmas. The only transitive axioms found were propositional extensionality, classical choice and quotient soundness.

With the [pinned Lean dependencies](lean/README.md) installed, run the following command at the repository root.

```sh
python3 -B lean/replay.py -j 2
```

The mathematical replay is independent of the typesetting tools. With Tectonic and its resources installed, the second check below also verifies the paper labels and proof links.

```sh
python3 -B build.py --offline --check
python3 -B lean/paper_map.py --offline --check
```

Omit `--check` to regenerate the PDF or the index. Omit `--offline` for a first build that needs Tectonic resources. The two vector copies of [Figure 1](paper/peaks-levels.pdf) are already included. Running `python3 checks/figure.py` with ReportLab installed recreates them.

## Rebuild and test the guide

The supplied HTML is generated from the article, the [reader annotations](guide/notes.txt), the [coverage map](lean/COVERAGE.md) and the Lean sources. With Python 3.9 or later, Tectonic and Pandoc with MathML support available, run the following at the repository root.

```sh
python3 -B guide/generate.py --offline
python3 -B guide/generate.py --offline --check
node checks/guide.cjs
```

The first command rebuilds the three HTML files. The second compares them with a fresh build and checks cross-references. The Node check uses only the standard library. It compares the surfaces with direct Fourier sums, checks every illustrated frequency budget and heat-map cell, and validates the embedded source and proof links.

The optional browser checks use Node.js and Playwright with Chromium installed. Run `node checks/browser.cjs` to exercise the controls, reader, note export and proof destinations in an isolated offline session. The environment variable `PW_HC_CHROME` can select an existing Chromium executable.

The formal audit checks the Lean statements. The [coverage map](lean/COVERAGE.md) supports a separate comparison with the written mathematics. Historical claims and priority require independent assessment.
