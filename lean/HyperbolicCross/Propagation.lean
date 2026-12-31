import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted propagation across dyadic slices

Row indices are frequency groups. Column indices are disjoint layers of the
last physical coordinate. The row estimates come from one-dimensional
propagation. The column estimates come from the projected missing part.
This file proves the resulting finite inequality with constants independent
of the number of groups.
-/

open Finset MeasureTheory
noncomputable section
namespace HyperbolicCross
namespace Propagation

/-- The factor on entry to row j, before paying for that row. -/
def weight (t : ℕ → ℝ) (j : ℕ) := Real.exp (-(∑ i ∈ range j, t i))

theorem weight_pos (t : ℕ → ℝ) (j : ℕ) : 0 < weight t j :=
  Real.exp_pos _

theorem weight_antitone {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) : Antitone (weight t) := by
  intro i j hij
  exact Real.exp_le_exp.mpr (neg_le_neg (sum_le_sum_of_subset_of_nonneg
    (range_mono hij) (fun k _ _ ↦ ht k)))

theorem weight_le_one {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) (j : ℕ) : weight t j ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg (fun i _ ↦ ht i)))

theorem weight_cancel (t : ℕ → ℝ) (j : ℕ) :
    weight t (j+1) * Real.exp (t j) = weight t j := by
  simp only [weight, sum_range_succ, ← Real.exp_add]
  congr 1
  ring

/-- At fixed layer ℓ the attenuation over all later frequency groups is geometric. -/
theorem geometric_column (q : ℝ) (n ℓ : ℕ) :
    (∑ j ∈ range n, if ℓ ≤ j then q ^ (j-ℓ) else 0) * (1-q) = 1 - q^(n-ℓ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    by_cases h : ℓ ≤ n
    · rw [ite_eq_left h, Nat.succ_sub h, pow_succ]
      ring
    · rw [ite_eq_right h, Nat.sub_eq_zero_of_le (by omega : n ≤ ℓ),
        Nat.sub_eq_zero_of_le (by omega : n.succ ≤ ℓ)]
      ring

/-- One-sided weighted entries, the only entries to which the local estimate applies. -/
def entry (t : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (j ℓ : ℕ) :=
  if ℓ ≤ j then weight t ℓ * U j ℓ else 0

/-- The first comparison S ≤ A + CH, with one exponential cancelled per row. -/
theorem row_estimate {t a D : ℕ → ℝ} {U : ℕ → ℕ → ℝ} {C : ℝ} {n : ℕ}
    (ht : ∀ j, 0 ≤ t j) (ha : ∀ j, 0 ≤ a j) (hu : ∀ j ℓ, 0 ≤ U j ℓ)
    (hc : 0 ≤ C)
    (row : ∀ j < n, D j ≤ a j + C * Real.exp (t j) *
      (∑ ℓ ∈ range n, if ℓ ≤ j then U j ℓ else 0)) :
    ∑ j ∈ range n, weight t (j+1) * D j ≤
      (∑ j ∈ range n, a j) + C * ∑ j ∈ range n, ∑ ℓ ∈ range n, entry t U j ℓ := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  refine (mul_le_mul_of_nonneg_left (row j (mem_range.mp hj))
    (weight_pos t (j+1)).le).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_of_le_one_left (ha j) (weight_le_one ht _)) ?_
  rw [← mul_assoc, mul_left_comm (weight t (j+1)) C, weight_cancel, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  refine sum_le_sum fun ℓ _ ↦ ?_
  by_cases h : ℓ ≤ j
  · rw [ite_eq_left h, entry, ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (weight_antitone ht h) (hu j ℓ)
  · simp [entry, h]

/-- The complementary triangle ℓ > j uses the weight after processing row j. -/
theorem triangle_estimate {t D : ℕ → ℝ} {U : ℕ → ℕ → ℝ} {n : ℕ}
    (ht : ∀ j, 0 ≤ t j) (hu : ∀ j ℓ, 0 ≤ U j ℓ)
    (hrow : ∀ j < n, (∑ ℓ ∈ range n, U j ℓ) ≤ D j) :
    ∑ ℓ ∈ range n, weight t ℓ * (∑ j ∈ range n, U j ℓ) ≤
      (∑ j ∈ range n, weight t (j+1) * D j) +
      (∑ j ∈ range n, ∑ ℓ ∈ range n, entry t U j ℓ) := by
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left (hrow j (mem_range.mp hj)) (weight_pos t (j+1)).le) _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ℓ _ ↦ ?_
  by_cases h : ℓ ≤ j
  · rw [entry, ite_eq_left h]
    exact le_add_of_nonneg_left <| mul_nonneg (weight_pos _ _).le (hu j ℓ)
  · rw [entry, ite_eq_right h, add_zero]
    exact mul_le_mul_of_nonneg_right (weight_antitone ht (by omega : j+1 ≤ ℓ)) (hu j ℓ)


/-- The factor 2(C+1) permits the final absorption without a reciprocal in the input. -/
theorem one_column {t : ℕ → ℝ} {U V : ℕ → ℕ → ℝ} {C δ q : ℝ} {n : ℕ}
    (ht : ∀ j, 0 ≤ t j) (hu : ∀ j ℓ, 0 ≤ U j ℓ) (hv : ∀ j ℓ, 0 ≤ V j ℓ)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hsmall : 2 * (C + 1) * δ ≤ 1 - q)
    (ℓ : ℕ)
    (localBound : ∀ j < n, ℓ ≤ j →
      U j ℓ ≤ 2 * V j ℓ + δ * q^(j-ℓ) * (∑ i ∈ range n, U i ℓ)) :
    2 * (C + 1) * (∑ j ∈ range n, entry t U j ℓ) ≤
      4 * (C + 1) * (∑ j ∈ range n, V j ℓ) +
      weight t ℓ * (∑ i ∈ range n, U i ℓ) := by
  let X := weight t ℓ * (∑ i ∈ range n, U i ℓ)
  have hX : 0 ≤ X := mul_nonneg (weight_pos t ℓ).le (sum_nonneg fun i _ ↦ hu i ℓ)
  have hC : 0 ≤ 2 * (C+1) := by linarith
  calc
    _ ≤ 4 * (C + 1) * (∑ j ∈ range n, V j ℓ) +
      (∑ j ∈ range n, if ℓ ≤ j then q^(j-ℓ) else 0) * (1-q) * X := by
        rw [mul_sum, mul_sum, sum_mul, sum_mul, ← sum_add_distrib]
        refine sum_le_sum fun j hj ↦ ?_
        by_cases h : ℓ ≤ j
        · rw [entry, ite_eq_left h, ite_eq_left h]
          have hp : 0 ≤ q^(j-ℓ) := pow_nonneg hq _
          have hv' := mul_le_of_le_one_left (hv j ℓ) (weight_le_one ht ℓ)
          calc
            _ ≤ 2 * (C + 1) * (weight t ℓ *
                (2 * V j ℓ + δ * q^(j-ℓ) * (∑ i ∈ range n, U i ℓ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (localBound j (mem_range.mp hj) h) (weight_pos _ _).le) hC
            _ = 4 * (C+1) * (weight t ℓ * V j ℓ) +
                q^(j-ℓ) * (2 * (C+1) * δ) * X := by unfold X; ring
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hv' (by linarith))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hp) hX)
        · rw [entry, ite_eq_right h, ite_eq_right h, mul_zero, zero_mul, zero_mul, add_zero]
          exact mul_nonneg (by linarith) (hv j ℓ)
    _ ≤ _ := by
       rw [geometric_column]
       exact add_le_add_right
         (mul_le_of_le_one_left hX (sub_le_self 1 (pow_nonneg hq _))) _

/-- Eliminate both auxiliaries H and X. The coefficient on the observed mass
is independent of the array width. -/
theorem absorb {C A S H X G : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hS : S ≤ A + C * H) (hX : X ≤ S + H)
    (hH : 2 * (C+1) * H ≤ 4 * (C+1) * G + X) :
    S ≤ 2 * A + 4 * C * G := by
  have hb : (C+1) * H ≤ 4*(C+1)*G + A := by linarith
  have hCH : C*H ≤ 4*C*G + A := by
    apply le_of_mul_le_mul_left _ (show 0 < C+1 by linarith)
    linarith only [mul_le_mul_of_nonneg_left hb hc, ha]
  linarith


/-- Weighted finite propagation. The vector a handles the initial rows in one block.
The observations V only have to cover the layers retained in the matrix.
The unused tail of each row of U is allowed in D. -/
theorem weighted_array {t a D : ℕ → ℝ} {U V : ℕ → ℕ → ℝ} {C δ q : ℝ} {n : ℕ}
    (ht : ∀ j, 0 ≤ t j) (ha : ∀ j, 0 ≤ a j)
    (hu : ∀ j ℓ, 0 ≤ U j ℓ) (hv : ∀ j ℓ, 0 ≤ V j ℓ)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hsmall : 2 * (C + 1) * δ ≤ 1 - q)
    (hrow : ∀ j < n, (∑ ℓ ∈ range n, U j ℓ) ≤ D j)
    (row : ∀ j < n, D j ≤ a j + C * Real.exp (t j) *
      (∑ ℓ ∈ range n, if ℓ ≤ j then U j ℓ else 0))
    (localBound : ∀ j < n, ∀ ℓ < n, ℓ ≤ j →
      U j ℓ ≤ 2 * V j ℓ + δ * q^(j-ℓ) * (∑ i ∈ range n, U i ℓ)) :
    (∑ j ∈ range n, D j) ≤ Real.exp (∑ j ∈ range n, t j) *
      (2 * (∑ j ∈ range n, a j) + 4 * C * ∑ ℓ ∈ range n, ∑ j ∈ range n, V j ℓ) := by
  apply (inv_mul_le_iff₀ (Real.exp_pos _)).mp
  rw [← Real.exp_neg]
  change weight t n * _ ≤ _
  have bound : weight t n * (∑ j ∈ range n, D j) ≤
      ∑ j ∈ range n, weight t (j+1) * D j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hD := (sum_nonneg (fun ℓ _ ↦ hu j ℓ)).trans (hrow j (mem_range.mp hj))
    exact mul_le_mul_of_nonneg_right (weight_antitone ht (mem_range.mp hj)) hD
  refine bound.trans (absorb hc (sum_nonneg fun j _ ↦ ha j)
    (row_estimate ht ha hu hc row) (triangle_estimate ht hu hrow) ?_)
  rw [sum_comm (f := entry t U), mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun ℓ hℓ ↦ one_column ht hu hv hc hq hsmall ℓ
    (fun j hj ↦ localBound j hj ℓ (mem_range.mp hℓ))


/-! ## The dyadic budget for measurable slices -/

/-- Each point can contribute at most twice its mass in the weighted tails. -/
theorem dyadic_pointwise {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) (n : ℕ) :
    (∑ j ∈ range n, if σ * 2^j < x then (2:ℝ)^j else 0) ≤ 2*x/σ := by
  induction n with
  | zero => simpa using div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx) hσ.le
  | succ n ih =>
    by_cases h : σ * 2^n < x
    · have hgeom := geom_sum_mul (2:ℝ) (n+1)
      calc
        _ ≤ ∑ j ∈ range (n+1), (2:ℝ)^j := by
          refine sum_le_sum fun j _ ↦ ?_
          split
          · exact le_rfl
          · exact pow_nonneg (by norm_num) _
        _ ≤ (2:ℝ)^(n+1) := by linarith
        _ ≤ _ := by
          rw [le_div_iff₀ hσ, pow_succ]
          linarith
    · rw [sum_range_succ, ite_eq_right h, add_zero]
      exact ih

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {τ : Ω → ℝ} {σ : ℝ}

/-- The large-fibre set for row j. -/
def bad (σ : ℝ) (τ : Ω → ℝ) (j : ℕ) := {y | σ * 2^j < τ y}

theorem measurable_bad (hτ : Measurable τ) (σ : ℝ) (j : ℕ) :
    MeasurableSet (bad σ τ j) :=
  measurableSet_lt measurable_const hτ

/-- Integrating the pointwise geometric estimate yields the exact factor two. -/
theorem dyadic_budget [IsFiniteMeasure μ] (hσ : 0 < σ) (hτ : Measurable τ)
    (hi : Integrable τ μ) (hp : ∀ y, 0 ≤ τ y) (n : ℕ) :
    (∑ j ∈ range n, 2^j * μ.real (bad σ τ j)) ≤ 2 * (∫ y, τ y ∂μ) / σ := by
  let v (j : ℕ) := (bad σ τ j).indicator (fun _ ↦ (2:ℝ)^j)
  have hv : ∀ j ∈ range n, Integrable (v j) μ :=
    fun j _ ↦ (integrable_const _).indicator (measurable_bad hτ σ j)
  calc
    _ = ∫ y, ∑ j ∈ range n, v j y ∂μ := by
      rw [integral_finsetSum _ hv]
      refine sum_congr rfl fun j _ ↦ ?_
      unfold v
      rw [integral_indicator_const _ (measurable_bad hτ σ j), smul_eq_mul, mul_comm]
    _ ≤ ∫ y, 2 * τ y / σ ∂μ := by
      refine integral_mono (integrable_finsetSum _ hv) ((hi.const_mul 2).div_const σ)
        (fun y ↦ ?_)
      simpa only [v, bad, Set.indicator, Set.mem_ofPred] using dyadic_pointwise hσ (hp y) n
    _ = _ := by rw [integral_div, integral_const_mul]

/-- A direct Markov bound, including the scale used to start the induction. -/
theorem slice_markov [IsFiniteMeasure μ] (hτ : Measurable τ)
    (hi : Integrable τ μ) (hp : ∀ y, 0 ≤ τ y) {a : ℝ}
    (ha : 0 < a) (hm : 16 * (∫ y, τ y ∂μ) ≤ a) :
    μ.real {y | a < τ y} ≤ 1 / 16 := by
  have hs : MeasurableSet {y | a < τ y} := measurableSet_lt measurable_const hτ
  have hint : (∫ y, {y | a < τ y}.indicator (fun _ ↦ a) y ∂μ) ≤ ∫ y, τ y ∂μ := by
    refine integral_mono ((integrable_const a).indicator hs) hi fun y ↦ ?_
    by_cases h : y ∈ {y | a < τ y}
    · rw [Set.indicator_of_mem h]; exact (show a < τ y from h).le
    · rw [Set.indicator_of_notMem h]; exact hp y
  rw [integral_indicator_const _ hs, smul_eq_mul] at hint
  apply le_of_mul_le_mul_right _ ha
  linarith

/-- The good sets are nested. Each layer enters the triangular array once. -/
def layer (σ : ℝ) (τ : Ω → ℝ) : ℕ → Set Ω
  | 0 => (bad σ τ 0)ᶜ
  | j+1 => (bad σ τ (j+1))ᶜ \ (bad σ τ j)ᶜ

theorem measurable_layer (hτ : Measurable τ) (σ : ℝ) (j : ℕ) :
    MeasurableSet (layer σ τ j) := by
  cases j with
  | zero => exact (measurable_bad hτ σ 0).compl
  | succ n => exact (measurable_bad hτ σ (n+1)).compl.diff (measurable_bad hτ σ n).compl

omit [MeasurableSpace Ω] in
theorem layer_le {y : Ω} {j : ℕ} (h : y ∈ layer σ τ j) : τ y ≤ σ * 2^j := by
  cases j with
  | zero => exact le_of_not_gt h
  | succ n => exact le_of_not_gt h.1


/-- The good part of row j is precisely the sum of layers up through j. -/
theorem sum_layers {f : Ω → ℝ} (hσ : 0 < σ) (hτ : Measurable τ)
    (hf : Integrable f μ) (j : ℕ) :
    (∑ ℓ ∈ range (j+1), ∫ y in layer σ τ ℓ, f y ∂μ) =
      ∫ y in (bad σ τ j)ᶜ, f y ∂μ := by
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    have hsub : (bad σ τ j)ᶜ ⊆ (bad σ τ (j+1))ᶜ := by
      intro y hy
      show ¬ σ * 2^(j+1) < τ y
      have h : τ y ≤ σ * 2^j := le_of_not_gt hy
      rw [pow_succ]
      linarith [mul_nonneg hσ.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)]
    rw [sum_range_succ, ih, layer, setIntegral_sdiff (measurable_bad hτ σ j).compl
      hf.integrableOn hsub]
    ring

theorem sum_layers_le {f : Ω → ℝ} (hσ : 0 < σ) (hτ : Measurable τ)
    (hf : Integrable f μ) (hp : ∀ y, 0 ≤ f y) (n : ℕ) :
    (∑ ℓ ∈ range n, ∫ y in layer σ τ ℓ, f y ∂μ) ≤ ∫ y, f y ∂μ := by
  cases n with
  | zero => simpa using (integral_nonneg (μ := μ) hp)
  | succ j =>
    rw [sum_layers hσ hτ hf]
    exact setIntegral_le_integral hf (Filter.Eventually.of_forall hp)

theorem sum_layers_ite {f : Ω → ℝ} (hσ : 0 < σ) (hτ : Measurable τ)
    (hf : Integrable f μ) {j n : ℕ} (hj : j < n) :
    (∑ ℓ ∈ range n, if ℓ ≤ j then ∫ y in layer σ τ ℓ, f y ∂μ else 0) =
      ∫ y in (bad σ τ j)ᶜ, f y ∂μ := by
  have heq : (range n).filter (fun ℓ ↦ ℓ ≤ j) = range (j+1) := by
    ext
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, heq, sum_layers hσ hτ hf]

omit [MeasurableSpace Ω] in
theorem sqrt_attenuation {y : Ω} {j ℓ : ℕ} (hσ : 0 < σ)
    (hy : y ∈ layer σ τ ℓ) (h : ℓ ≤ j) :
    Real.sqrt (τ y / 2^j) ≤ Real.sqrt σ * (Real.sqrt (1/2))^(j-ℓ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hσ.le, ← pow_mul, Nat.mul_comm (j-ℓ) 2,
    pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2), div_pow, one_pow,
    div_le_iff₀ (by positivity)]
  have heq : (2:ℝ)^j = 2^(j-ℓ) * 2^ℓ := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [heq, ← mul_assoc, mul_assoc σ, one_div, inv_mul_cancel₀ (by positivity), mul_one]
  exact layer_le hy


/-! ## Converting analytic hypotheses to array estimates -/

variable {d g : ℕ → Ω → ℝ} {obs : Ω → ℝ} {C P B : ℝ} {n : ℕ}

/-- Integrate the projected error only where the current frequency group can pay for it. -/
theorem projection_on_layer (hσ : 0 < σ) (hτ : Measurable τ) (hP : 0 ≤ P)
    (hdi : ∀ i, Integrable (d i) μ) (hd : ∀ i y, 0 ≤ d i y)
    (hgi : ∀ i, Integrable (g i) μ) {j ℓ : ℕ} (h : ℓ ≤ j)
    (hproj : ∀ y, d j y ≤ 2 * g j y + P * Real.sqrt (τ y / 2^j) *
      (∑ i ∈ range n, d i y)) :
    (∫ y in layer σ τ ℓ, d j y ∂μ) ≤
      2 * (∫ y in layer σ τ ℓ, g j y ∂μ) + (P * Real.sqrt σ) *
      (Real.sqrt (1/2))^(j-ℓ) * (∑ i ∈ range n, ∫ y in layer σ τ ℓ, d i y ∂μ) := by
  let k := (P * Real.sqrt σ) * (Real.sqrt (1/2))^(j-ℓ)
  have he : Integrable (fun y ↦ ∑ i ∈ range n, d i y) μ :=
    integrable_finsetSum _ (fun i _ ↦ hdi i)
  calc
    _ ≤ ∫ y in layer σ τ ℓ, 2 * g j y + k * (∑ i ∈ range n, d i y) ∂μ := by
      refine setIntegral_mono_on (hdi j).integrableOn
        (((hgi j).const_mul 2).add (he.const_mul k)).integrableOn
        (measurable_layer hτ σ ℓ) fun y hy ↦ ?_
      refine (hproj y).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ ↦ hd i y)) _)
      unfold k
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_attenuation hσ hy h) hP
    _ = _ := by
      rw [integral_add ((hgi j).const_mul 2).integrableOn (he.const_mul k).integrableOn,
        integral_const_mul, integral_const_mul, integral_finsetSum _ (fun i _ ↦
          (hdi i).integrableOn)]


/-- All rows may use the same starting set, with threshold sixteen times the total fibre mass.
This avoids selecting a first large row or handling an empty large-row block separately. -/
def start (μ : Measure Ω) (τ f : Ω → ℝ) (σ C : ℝ) :=
  C * Real.exp (C * ((∫ y, τ y ∂μ) / σ)) *
    (∫ y in {y | 16 * (∫ v, τ v ∂μ) < τ y}ᶜ, f y ∂μ)

/-- The exponent assigned to row j, even for rows covered by the starting set. -/
def charge (μ : Measure Ω) (τ : Ω → ℝ) (σ C : ℝ) (j : ℕ) :=
  C * (2^j * μ.real (bad σ τ j))

theorem start_nonneg {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y) (hc : 0 ≤ C) :
    0 ≤ start μ τ f σ C :=
  mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (integral_nonneg hf)

/-- Apply one-dimensional propagation either on the common starting set or on the
row's own good set. Both choices have complement of measure at most one sixteenth. -/
theorem propagation_row [IsFiniteMeasure μ] {f : Ω → ℝ} (hσ : 0 < σ)
    (hτ : Measurable τ) (hi : Integrable τ μ) (hp : ∀ y, 0 ≤ τ y)
    (hfi : Integrable f μ) (hf : ∀ y, 0 ≤ f y) (hc : 0 ≤ C) {j : ℕ} (hj : j < n)
    (hprop : ∀ Y : Set Ω, MeasurableSet Y → μ.real Y ≤ 1 / 16 →
      (∫ y, f y ∂μ) ≤ C * Real.exp (C * (2^j * μ.real Y)) * (∫ y in Yᶜ, f y ∂μ)) :
    (∫ y, f y ∂μ) ≤ start μ τ f σ C + C * Real.exp (charge μ τ σ C j) *
      (∑ ℓ ∈ range n, if ℓ ≤ j then ∫ y in layer σ τ ℓ, f y ∂μ else 0) := by
  rw [sum_layers_ite hσ hτ hfi hj]
  let M := ∫ y, τ y ∂μ
  by_cases h : 16*M ≤ σ * 2^j
  · have hY : μ.real (bad σ τ j) ≤ 1/16 := slice_markov hτ hi hp (by positivity) h
    exact (hprop _ (measurable_bad hτ σ j) hY).trans
      (le_add_of_nonneg_left (start_nonneg hf hc))
  · let Y := {y | 16*M < τ y}
    have hY : μ.real Y ≤ 1/16 :=
      slice_markov hτ hi hp (lt_trans (by positivity) (lt_of_not_ge h)) le_rfl
    have hexp : 2^j * μ.real Y ≤ M / σ := by
      refine (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (2:ℝ)^j)).trans ?_
      rw [le_div_iff₀ hσ]
      linarith
    have hb : (∫ y, f y ∂μ) ≤ start μ τ f σ C := by
      refine (hprop Y (measurableSet_lt measurable_const hτ) hY).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hexp hc)) hc) (integral_nonneg hf)
    exact hb.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (integral_nonneg hf)))


/-- The induction hypothesis on the common set uses the observed mass once. -/
theorem sum_start (hτ : Measurable τ) (hc : 0 ≤ C) (hB : 0 ≤ B)
    (hdi : ∀ i, Integrable (d i) μ) (hoi : Integrable obs μ) (ho : ∀ y, 0 ≤ obs y)
    (hbase : ∀ y, τ y ≤ 16 * (∫ v, τ v ∂μ) → ∑ i ∈ range n, d i y ≤ B * obs y) :
    (∑ j ∈ range n, start μ τ (d j) σ C) ≤
      C * Real.exp (C * ((∫ y, τ y ∂μ) / σ)) * (B * ∫ y, obs y ∂μ) := by
  let Y := {y | 16 * (∫ v, τ v ∂μ) < τ y}
  unfold start
  rw [← mul_sum, ← integral_finsetSum _ (fun i _ ↦ (hdi i).integrableOn)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (Real.exp_pos _).le)
  calc
    _ ≤ (∫ y in Yᶜ, B * obs y ∂μ) := by
      exact setIntegral_mono_on (integrable_finsetSum _ (fun i _ ↦ hdi i)).integrableOn
        (hoi.const_mul B).integrableOn (measurableSet_lt measurable_const hτ).compl
        (fun y hy ↦ hbase y (le_of_not_gt hy))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hoi (Filter.Eventually.of_forall ho)) hB

theorem sum_observed (hσ : 0 < σ) (hτ : Measurable τ)
    (hgi : ∀ i, Integrable (g i) μ) (hg : ∀ i y, 0 ≤ g i y)
    (hoi : Integrable obs μ) (hobs : ∀ y, ∑ i ∈ range n, g i y ≤ obs y) :
    (∑ ℓ ∈ range n, ∑ j ∈ range n, ∫ y in layer σ τ ℓ, g j y ∂μ) ≤
      ∫ y, obs y ∂μ := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range n, ∫ y, g j y ∂μ :=
      sum_le_sum fun j _ ↦ sum_layers_le hσ hτ (hgi j) (hg j) n
    _ ≤ _ := by
      rw [← integral_finsetSum _ (fun j _ ↦ hgi j)]
      exact integral_mono (integrable_finsetSum _ (fun i _ ↦ hgi i)) hoi hobs


/-- Mean-square propagation for an arbitrary number of dyadic groups.

The hypotheses left to the application are the observed-energy bound, the
lower-dimensional bound on small fibres, the pointwise projected error,
and the one-dimensional propagation inequality for each group. All dyadic
summation, measure estimates and absorption are part of the proof. -/
theorem integrated_propagation [IsFiniteMeasure μ]
    (hσ : 0 < σ) (hτ : Measurable τ) (hi : Integrable τ μ) (hp : ∀ y, 0 ≤ τ y)
    (hc : 0 ≤ C) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hsmall : 2 * (C + 1) * (P * Real.sqrt σ) ≤ 1 - Real.sqrt (1/2))
    (hdi : ∀ i, Integrable (d i) μ) (hd : ∀ i y, 0 ≤ d i y)
    (hgi : ∀ i, Integrable (g i) μ) (hg : ∀ i y, 0 ≤ g i y)
    (hoi : Integrable obs μ) (ho : ∀ y, 0 ≤ obs y)
    (hobs : ∀ y, ∑ i ∈ range n, g i y ≤ obs y)
    (hbase : ∀ y, τ y ≤ 16 * (∫ v, τ v ∂μ) → ∑ i ∈ range n, d i y ≤ B * obs y)
    (hproj : ∀ j < n, ∀ y, d j y ≤ 2 * g j y + P * Real.sqrt (τ y / 2^j) *
      (∑ i ∈ range n, d i y))
    (hprop : ∀ j < n, ∀ Y : Set Ω, MeasurableSet Y → μ.real Y ≤ 1 / 16 →
      (∫ y, d j y ∂μ) ≤ C * Real.exp (C * (2^j * μ.real Y)) *
        (∫ y in Yᶜ, d j y ∂μ)) :
    (∫ y, ∑ j ∈ range n, d j y ∂μ) ≤
      Real.exp (C * (2 * (∫ y, τ y ∂μ) / σ)) *
        (2 * (C * Real.exp (C * ((∫ y, τ y ∂μ) / σ)) * (B * ∫ y, obs y ∂μ)) +
        4 * C * ∫ y, obs y ∂μ) := by
  let t := charge μ τ σ C
  let a := fun j ↦ start μ τ (d j) σ C
  let U := fun j ℓ ↦ ∫ y in layer σ τ ℓ, d j y ∂μ
  let V := fun j ℓ ↦ ∫ y in layer σ τ ℓ, g j y ∂μ
  have ht : ∀ j, 0 ≤ t j :=
    fun j ↦ mul_nonneg hc (mul_nonneg (by positivity) measureReal_nonneg)
  have ha : ∀ j, 0 ≤ a j := fun j ↦ start_nonneg (hd j) hc
  have hu : ∀ j ℓ, 0 ≤ U j ℓ := fun j _ ↦ integral_nonneg (hd j)
  have hv : ∀ j ℓ, 0 ≤ V j ℓ := fun j _ ↦ integral_nonneg (hg j)
  have hbudget : ∑ j ∈ range n, t j ≤ C * (2 * (∫ y, τ y ∂μ) / σ) := by
    unfold t charge
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (dyadic_budget hσ hτ hi hp n) hc
  rw [integral_finsetSum _ (fun j _ ↦ hdi j)]
  refine (weighted_array (D := fun j ↦ ∫ y, d j y ∂μ) (n := n)
    ht ha hu hv hc (Real.sqrt_nonneg _) hsmall
    (fun j _ ↦ sum_layers_le hσ hτ (hdi j) (hd j) n)
    (fun j hj ↦ propagation_row hσ hτ hi hp (hdi j) (hd j) hc hj (hprop j hj))
    (fun j hj _ _ h ↦ projection_on_layer hσ hτ hP hdi hd hgi h (hproj j hj))).trans ?_
  refine mul_le_mul (Real.exp_le_exp.mpr hbudget) ?_ ?_ (Real.exp_pos _).le
  · exact add_le_add (mul_le_mul_of_nonneg_left (sum_start hτ hc hB hdi hoi ho hbase)
      (by norm_num)) (mul_le_mul_of_nonneg_left (sum_observed hσ hτ hgi hg hoi hobs)
      (by positivity))
  · exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun j _ ↦ ha j))
      (mul_nonneg (by positivity) (sum_nonneg fun ℓ _ ↦ sum_nonneg fun j _ ↦ hv j ℓ))

end Propagation
end HyperbolicCross

