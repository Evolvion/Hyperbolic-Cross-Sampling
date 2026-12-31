#!/usr/bin/env python3
"""Build a label-to-declaration index using the actual article and Lean sources."""

import argparse
from pathlib import Path
import sys

import replay

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
import build

# Each numbered result has one row. Equations follow their role in the proof.
# The first declarations in each row are the entry points to read first.
MAIN = [
    ("th:sampling eq:lower", "Sampling",
     "The lower factor 1/[2(43h²)^h] holds for all m ≥ N. For each κ > 0 the upper bound holds eventually in N, "
     "uniformly over m ≥ N(log N)^(h+κ).",
     "Optimal.sampling_lower Optimal.sampling_upper"),
    ("cor:power eq:power", "Bounded loss",
     "Both losses at a fixed power, with the integer floor in the sampling budget. "
     "The two eventual boundedness statements are equivalences for sequences.",
     "Optimal.power_law Optimal.bounded_sampling_iff Optimal.bounded_missing_iff"),
    ("th:volume eq:global", "Missing volume",
     "The two exponential rates may have different constants. The same theorem includes "
     "the matching profile up to cJ/N. The second declaration proves divergence above that scale.",
     "Optimal.volume_law Optimal.transition_divergence"),
    ("prop:weight eq:finite", "A finite obstruction",
     "Both bounds at the optimal losses. The witness for each sample set uses one translation "
     "and strictly positive weights. The missing-set witness uses all weights equal to one.",
     "Optimal.finite_obstruction PeakFamily.sampling_witness PeakFamily.missing_witness"),
    ("lem:shapes eq:grid", "Separated shapes",
     "The grid has (K+1)^h shapes. The row estimate and the spectral condition on each square "
     "are proved together, including the case K = 0.",
     "separated_shapes separated_obstruction"),
    ("prop:design eq:design", "Recursive grids",
     "For every radix r ≥ 2 and depth P ≥ 0 the same design satisfies both budgets. "
     "The dimension recursion starts at h = 0.",
     "tensor_design single_design design_step"),
    ("lem:kernel eq:kernels", "Two simultaneous bounds",
     "A single finite Fourier polynomial has coefficient one on the cross, satisfies "
     "both norm bounds and reproduces every input by convolution.",
     "Kernel.simultaneous Kernel.poly_fourier Kernel.reproduces"),
    ("lem:band", "One high coordinate",
     "For every even order q = 2k ≥ 2, the delay k+1 gives the required cancellation "
     "against each local measure. The constant depends only on k.",
     "Kernel.bands_local Kernel.delayed_cancellation bands_norm"),
    ("lem:local eq:local", "Local gain",
     "The local supremum is over all centres and all shapes up to the stated depth. "
     "The two operators are the true and false cases of the same Boolean parameter.",
     "Kernel.gain_sup Kernel.local_gain_levels Kernel.gainSlice_band"),
    ("th:energy eq:energy", "Mean-square propagation",
     "The unconditional statement takes δ = 16^(-(d+1)) and supplies one constant for "
     "all bandwidths, polynomials and measurable exceptional sets in dimension d.",
     "Energy.mean_square_unconditional Energy.mean_square Energy.propagate"),
    ("lem:packing eq:packing", "Removal",
     "One residual set S works simultaneously for every continuous test function. "
     "The removed part is F = E ∖ S. The squared integral uses the actual local supremum.",
     "Kernel.removal_sup Kernel.select_region Greedy.greedy_moment"),
    ("lem:sparse eq:sparse", "Sparse part",
     "Both fine operators obey the sparse bound with exponents 1−1/(2p) and 1/(2p). "
     "The supremum statement sets p = 64d.",
     "Kernel.sparse_sup Kernel.local_sparse Sparse.dyadic_moment"),
    ("th:moment eq:moment", "Uniform moment estimate",
     "The supremum ranges over nonzero complex polynomials. The denominator is positive "
     "for each such input. The two constants are uniform over all real q ≥ 1 and N ≥ 1.",
     "Optimal.moment_law Optimal.moment_positive moment_law"),
]

ROUTES = [
    ("§1 · The two losses", [
        ("eq:norming", "Sampling uses an extended nonnegative infimum. "
         "It is infinite exactly when no design has finite loss.",
         "Optimal.norming_eq_complex Optimal.norming_eq_real Optimal.norming_eq_top_iff"),
        ("", "Rotation and taking the real part preserve the two admissibility tests. "
         "The missing-set loss is a least real constant, equal to one at b = 0.",
         "norms_iff_complex controls_iff_complex Optimal.missing_least "
         "Optimal.missing_least_complex Optimal.missing_zero"),
        ("eq:profile", "The dyadic level is the natural-number logarithm to base two. "
         "The identity rewrites the profile using the width J and the nonnegative penalty.",
         "Volume.profile_eq Volume.profile_one"),
    ]),
    ("§2 · Comparison and dimension", [
        ("eq:transfer", "A translated set avoids the exceptional set and any null set "
         "where the observed bound fails.",
         "Optimal.transfer Norms.controls exists_shift_avoiding"),
        ("eq:dimension", "Fourier independence gives the exact complex dimension. "
         "Box counts give the comparison with NH^h and the restriction on injective data.",
         "Energy.cross_finrank Optimal.dimension_height Energy.grid_card_lower "
         "Energy.grid_card_upper dimension_of_injective"),
        ("", "The volume obstruction also yields the sampling rate. A prescribed sampling "
         "loss implies an explicit lower bound on m.",
         "width_of_injective Optimal.lower_via_volume Optimal.prescribed_budget"),
    ]),
    ("§§3–4 · Lower bounds", [
        ("eq:max", "The pointwise inequality, averaging and reciprocal sum give the weights.",
         "weighted_max translate_average reciprocal_sum weighted_peak"),
        ("eq:fejer", "The decay estimate is for nonzero arguments. The value at zero is "
         "handled separately, as are the integral and exact degree.",
         "stripPeak_decay stripPeak_zero stripPeak_mean stripPeak_degree"),
        ("", "Product peaks, row sums and the choice of parameters give the direct lower bound.",
         "atom_overlap atom_shift_sq_mem shape_row spacing_choice Norms.log_bound sampling_lower"),
        ("", "A grid handles the profile term. A single coordinate handles the exponential term.",
         "volume_grid volume_lower Controls.exponential_lower missing_lower"),
    ]),
    ("§5 · Sampling and recovery", [
        ("eq:rule", "The two representations of the kernel agree. Its support, low modes, "
         "exact grid rule and √3 operator estimate are checked separately.",
         "poussinKernel_eq_fejer poussinKernel_support poussinKernel_reproduces "
         "rule_eq_poussinKernel rule_mode rule_bound_sqrt_three"),
        ("", "The first-axis differences telescope. Choosing the radix then gives both "
         "the logarithmic and fixed-power budgets.",
         "diffRule_sum diffRule_bound slice_mem rule_exact upper_log_parameters "
         "sampling_log_upper upper_parameters sampling_power_upper"),
        ("", "Invert the two power laws at a fixed loss. Allowing a different finite "
         "loss yields a strictly larger admissible missing-volume power.",
         "Optimal.prescribed_power saving_constants saving_threshold no_largest_missing_power"),
        ("", "Deterministic adaptive recovery with adversarial errors of magnitude at most ε > 0 "
         "has infimal worst-case error εB, also when the loss is infinite.",
         "Recovery.minimax_eq Recovery.minimax_eq_top Recovery.Achieves.design "
         "Recovery.recovery_functional Recovery.design_achieves"),
    ]),
    ("§6 · Reproducing kernels", [
        ("eq:window", "Flat low modes and support of the two one-dimensional windows.",
         "Kernel.window_bound Kernel.window_integral Kernel.symbol_low Kernel.symbol_high"),
        ("eq:annuli", "The dyadic difference bound telescopes uniformly at each point.",
         "Kernel.window_drop Kernel.window_sum Kernel.layer_sum"),
        ("eq:combination", "The simplex sum is a finite polynomial. Summing one coordinate "
         "first controls its integral. The multiplier of the unshifted fine operator is in [0,1].",
         "Kernel.poly_expansion Kernel.coeffs_low Kernel.poly_rows Kernel.integral_depth "
         "Kernel.bound_depth Kernel.coeffs_range"),
        ("eq:absorb", "Split the convolution at a maximizer, then choose the spacing "
         "when the missing volume is very small.",
         "Kernel.short_split Kernel.Reproduces.short Kernel.short Volume.Short.profile_bound"),
    ]),
    ("§7 · Local moments", [
        ("", "The translated peak defines a probability measure. Every continuous function "
         "has a finite local supremum bounding every local norm.",
         "Kernel.bump_normalized Kernel.localNorm_weighted Kernel.supLocal_spec"),
        ("eq:split", "The coarse estimate holds at the actual global maximum and local supremum.",
         "Kernel.split_sup Kernel.coarse_split Kernel.weighted_missing"),
        ("eq:tensor", "A coarser shape dominates each tensor and controls its weighted moment.",
         "Kernel.layer_bound Kernel.coarse_shape Kernel.tensor_bump Kernel.tensor_moment"),
    ]),
    ("§8 · Propagation and contraction", [
        ("eq:circle", "Polynomial growth and the Poisson formula give the small-set "
         "circle bound with constant 16.",
         "Small.polynomial_growth Small.poisson_upper Small.polynomial_estimate circle_small_sixteen"),
        ("eq:circleenergy", "An extra discarded set converts a supremum estimate to an energy estimate.",
         "Propagation.discarded_mass Propagation.scalar_propagation"),
        ("eq:projection", "Count frequency pairs, bound the fourth moment, and apply "
         "duality to the restriction of any square-integrable function.",
         "Energy.pair_count Energy.product_mass Energy.fourth_bound "
         "Energy.projection_mass Energy.projection_missing"),
        ("eq:slice", "Apply the restricted projection to a fibre and its frequency group.",
         "Energy.project Energy.block_projection Energy.block_parseval"),
        ("eq:row", "Each row has a one-dimensional propagation estimate at its own bandwidth.",
         "Energy.slice_circle Propagation.circle_row"),
        ("eq:triangular", "Split the bad sets into nested layers. The total exponent is "
         "controlled by the dyadic budget.",
         "Propagation.propagation_row Propagation.dyadic_budget Propagation.sum_start"),
        ("eq:three", "Weighted rows, the triangular array and geometric columns give the "
         "three bounds. Absorb the remaining multiple of the unknown energy.",
         "Propagation.row_estimate Propagation.triangle_estimate Propagation.one_column "
         "Propagation.absorb Propagation.weighted_array Propagation.integrated_propagation"),
        ("eq:resolvent", "A multiplier in [0,1] contracts on the missing part. The "
         "resolvent estimate specializes this to the fine kernel.",
         "Energy.multiplier_contraction Energy.resolvent Kernel.fine_resolvent"),
    ]),
    ("§9 · Closing the volume bound", [
        ("eq:overlap", "Shifted fourth powers obey the scale-overlap estimate. "
         "The average decays geometrically in the distance between shapes.",
         "Kernel.bump_overlap_fourth Kernel.scale_overlap_gap Kernel.sparseWeight_average"),
        ("eq:dense", "Apply the resolvent and take the square root of the removal bound, "
         "retaining the density power −5/8.",
         "Kernel.local_outside Kernel.dense_factor Kernel.dense_bound"),
        ("eq:master", "Bound the local supremum in terms of the global maximum. "
         "The same two quantities enter the coarse estimate.",
         "Kernel.local_combine Kernel.local_scalar Kernel.master_sup Kernel.volume_local"),
        ("eq:closing", "Choose the integer spacing and density, then absorb the decaying term.",
         "absorption_spacing absorption_local absorption_reduction absorption_close volume_absorption"),
        ("eq:interpolation", "Quantile nodes and chord comparison give the large-set circle "
         "estimate by Lagrange interpolation. Slicing lifts it to the full torus.",
         "Large.quantile_nodes Large.quantile_chords Large.polygon_denominator "
         "Large.interpolation_bound circle_large_bound CircleRemez.controls_linear Volume.slicing_upper"),
        ("", "Combine the very small, intermediate and large volume regimes. "
         "The proof discharges all analytic inputs before passing to the least constant.",
         "Kernel.crude Volume.profile_upper Volume.exponential_upper Volume.law_of_bounds volume_law"),
    ]),
    ("Appendix A · The second obstruction", [
        ("eq:layer", "An unsquared layer has a common maximum. Its integer moments bound "
         "all real moments using the ceiling of q.",
         "Moments.layer_mem Moments.layer_zero Moments.layer_max Moments.first_moment "
         "Moments.integer_moment Moments.real_moment"),
        ("", "Choose the grid and kernel spacing. The lower estimate supplies an explicit witness. "
         "Translation and injectivity give the rate in (2) with a different dimension-dependent constant.",
         "Moments.grid_parameters moment_lower Kernel.Reproduces.moment_upper "
         "moment_translate Norms.moment_sampling"),
    ]),
]

KINDS = {"th": "Theorem", "cor": "Corollary", "lem": "Lemma", "prop": "Proposition"}


def render(labels):
    loc = {}
    graph, statements = replay.project(loc)
    required = {k for k in labels if k.partition(":")[0] in {*KINDS, "eq"}}
    covered, used = set(), set()
    results = {k for k in required if not k.startswith("eq:")}
    equations = required - results
    if (len(results), len(equations)) != (13, 39):
        raise ValueError("Check the numbered results and equations after the article changed.")

    def ref(key):
        if key in covered or key not in required:
            raise ValueError(f"Duplicate or unexpected paper label {key}")
        covered.add(key)
        no, page = labels[key]
        kind = key.split(":")[0]
        label = f"({no})" if kind == "eq" else f"{KINDS[kind]} {no}"
        return f"[{label}](../{build.PDF}#page={page})"

    def links(names):
        out = []
        for short in names.split():
            full = f"{replay.PROJECT}.{short}"
            if full not in statements:
                raise ValueError(f"Unknown public Lean theorem {full}")
            used.add(full)
            file, line = loc[full]
            out.append(f"[`{short}`]({file}#L{line})")
        if not out:
            raise ValueError("Missing Lean theorem")
        return " · ".join(out)

    rows = []
    for keys, title, note, names in MAIN:
        paper = keys.split()
        if len(results.intersection(paper)) != 1 or paper[0] not in results:
            raise ValueError(f"Expected one numbered result in {keys}")
        key, *eqs = paper
        anchor = ref(key)
        _, page = labels[key]
        eq = ", ".join(ref(k) for k in eqs)
        rows.append(f"| {anchor} · {title} | {page} | {eq or '—'} | {note} {links(names)} |")
    if results - covered:
        raise ValueError(f"Unmapped results: {results - covered}")

    groups = []
    for heading, items in ROUTES:
        groups.extend(["", f"### {heading}", ""])
        for tags, note, names in items:
            eq = ", ".join(ref(k) for k in tags.split())
            groups.append(f"- {(eq + ' ') if eq else ''}{note} {links(names)}")
    if required != covered:
        raise ValueError(f"Unmapped labels: {required ^ covered}")

    intro = [
        "# From the paper to Lean",
        "",
        f"[Read the paper](../{build.PDF}) · [Run the verification](README.md) · "
        "[All modules](HyperbolicCross.lean)",
        "",
        f"The index covers **{len(results)} of {len(results)} numbered results** and "
        f"**{len(equations)} of {len(equations)} numbered equations**. It points to "
        f"{len(used)} of the {len(statements)} named public theorems and lemmas in "
        f"{len(graph)} project modules, including the umbrella module. "
        "Each link opens the relevant paper page or Lean declaration.",
        "",
        "Lean checks the formal statements and proofs. This index records the mathematical "
        "correspondence with the article. Its consistency check matches the printed labels "
        "and source declarations. Definitions and intermediate displays can correspond to "
        "several declarations or to a step inside a proof. Counting the links does not "
        "establish that correspondence. Literature comparisons, priority, the illustration "
        "and questions left open in the text are outside the formal claims.",
        "",
        "## Reading the statements",
        "",
        "- All names below omit the namespace `HyperbolicCross.`. "
        "The paper uses d = h + 1. The sampling grid uses one distinguished coordinate "
        "and h free coordinates. Reindexing transfers the volume estimate from Fin (h+1) "
        "to the same torus.",
        "- The space is the complex span of characters with product cost at most N. "
        "Haar measure has total mass one. An essential bound is expressed as an almost "
        "everywhere bound on the complement of a measurable set.",
        "- The constants implicit in the paper’s comparison signs are explicit expressions "
        "or existentially quantified positive constants in Lean. Eventual estimates use "
        "the filter at infinity on the natural numbers. The threshold may depend on the "
        "fixed parameters quantified beforehand.",
        "",
        "## Numbered results",
        "",
        "| Result | Page | Equation | Scope and entry points |",
        "| --- | ---: | --- | --- |",
    ]
    text = "\n".join(intro + rows + ["", "## Proofs and intermediate estimates"] + groups) + "\n"
    print(f"Matched {len(results)} results, {len(equations)} equations and {len(used)} named Lean declarations.")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the index and PDF without writing")
    parser.add_argument("--offline", action="store_true", help="use cached Tectonic resources")
    args = parser.parse_args()
    with build.compiled(args.offline) as work:
        if (work / "article.pdf").read_bytes() != (ROOT.parent / build.PDF).read_bytes():
            raise SystemExit("The paper differs from a fresh build. Rebuild the PDF first.")
        content = render(build.markers(work)[0])
    path = ROOT / "COVERAGE.md"
    if args.check:
        if not path.is_file() or path.read_text() != content:
            raise SystemExit("The index differs from the paper or Lean sources.")
        print("Matched", path.name)
    else:
        path.write_text(content)
        print("Built", path.name)


if __name__ == "__main__":
    main()
