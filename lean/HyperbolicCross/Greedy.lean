import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Greedy removal for a family of bounded weights

Whenever a test fails on the remaining set, remove the part on which its
weight is large. The removed mass pays for the integral of every admissible
nonnegative function simultaneously. The index set can be infinite.
-/

open MeasureTheory
noncomputable section
namespace HyperbolicCross.Greedy

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p : I → Ω → ℝ} {M : I → ℝ} {D A l : ℝ} {T E F : Set Ω}

/-- Threshold for a weight to be included in the removed set. -/
def threshold (A l : ℝ) := (l / (2*A)) ^ (1/4:ℝ)

theorem threshold_pos (hA : 0 < A) (hl : 0 < l) : 0 < threshold A l := by
  unfold threshold
  positivity

theorem threshold_fourth (hA : 0 < A) (hl : 0 < l) :
    threshold A l ^ 4 = l / (2*A) := by
  unfold threshold
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem threshold_inv (hA : 0 < A) (hl : 0 < l) :
    (threshold A l)⁻¹ = (2*A/l)^(1/4:ℝ) := by
  rw [threshold, ← Real.inv_rpow (by positivity), inv_div]

/-- Every fourth-power test is small on the remainder. -/
def Sparse (μ : Measure Ω) (p : I → Ω → ℝ) (M : I → ℝ) (l : ℝ) (T : Set Ω) : Prop :=
  ∀ i, M i * (∫ x in T, (p i x)^4 ∂μ) ≤ l

/-- The charge is proportional to the actual removed mass. The quantifiers
place the choice of a test function after the choice of the set. -/
def Charged (μ : Measure Ω) (p : I → Ω → ℝ) (M : I → ℝ) (A l : ℝ) (F : Set Ω) : Prop :=
  ∀ v : Ω → ℝ, Integrable v μ → (∀ x, 0 ≤ v x) →
    ∀ V : ℝ, 0 ≤ V → (∀ i, M i * (∫ x, p i x * v x ∂μ) ≤ V) →
      (∫ x in F, v x ∂μ) ≤ (2 * μ.real F / l) * (2*A/l)^(1/4:ℝ) * V

theorem charged_empty : Charged μ p M A l ∅ := by
  intro v _ _ V _ _
  simp

theorem Charged.union [IsFiniteMeasure μ] {G : Set Ω} (hF : Charged μ p M A l F)
    (hG : Charged μ p M A l G) (hg : MeasurableSet G) (hd : Disjoint F G) :
    Charged μ p M A l (F ∪ G) := by
  intro v hi hv V hV hbound
  rw [setIntegral_union hd hg hi.integrableOn hi.integrableOn, measureReal_union hd hg]
  exact (add_le_add (hF v hi hv V hV hbound) (hG v hi hv V hV hbound)).trans_eq (by ring)

theorem Charged.bound [IsFiniteMeasure μ] (hF : Charged μ p M A l F)
    (hA : 0 < A) (hl : 0 < l) (hFE : F ⊆ E)
    (v : Ω → ℝ) (hi : Integrable v μ) (hv : ∀ x, 0 ≤ v x)
    (V : ℝ) (hV : 0 ≤ V) (hbound : ∀ i, M i * (∫ x, p i x * v x ∂μ) ≤ V) :
    (∫ x in F, v x ∂μ) ≤ (2 * μ.real E / l) * (2*A/l)^(1/4:ℝ) * V := by
  refine (hF v hi hv V hV hbound).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (measureReal_mono hFE) (by norm_num)) hl.le) (by positivity)) hV

theorem weighted_integrable {w v : Ω → ℝ} (hm : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) (hi : Integrable v μ) :
    Integrable (fun x ↦ w x * v x) μ := by
  refine hi.bdd_mul (c := 1) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (h0 x)]
  exact h1 x

/-- A single failed test removes at least l/2 in units of its own scale. -/
theorem removed_mass [IsFiniteMeasure μ] {w : Ω → ℝ} {m : ℝ}
    (hm : Measurable w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    (hm0 : 0 < m) (hA : 0 < A) (hl : 0 < l)
    (hT : MeasurableSet T) (hsize : m * μ.real T ≤ A)
    (hfail : l < m * (∫ x in T, (w x)^4 ∂μ)) :
    l/2 < m * μ.real (T ∩ {x | threshold A l ≤ w x}) := by
  let R := T ∩ {x | threshold A l ≤ w x}
  have hR : MeasurableSet R := hT.inter (measurableSet_le measurable_const hm)
  have hsub : R ⊆ T := Set.inter_subset_left
  have hb (x : Ω) : (w x)^4 ≤ 1 := pow_le_one₀ (h0 x) (h1 x)
  have hi : Integrable (fun x ↦ (w x)^4) μ := by
    refine Integrable.of_bound (hm.pow_const 4).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (h0 x) _)]
    exact hb x
  have hhigh : (∫ x in R, (w x)^4 ∂μ) ≤ μ.real R := calc
    _ ≤ (∫ _ in R, (1:ℝ) ∂μ) :=
      setIntegral_mono_on hi.integrableOn (integrable_const _) hR (fun x _ ↦ hb x)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hlow : m * (∫ x in T \ R, (w x)^4 ∂μ) ≤ l/2 := calc
    _ ≤ m * (∫ _ in T \ R, threshold A l ^ 4 ∂μ) := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hi.integrableOn
        (integrable_const _) (hT.diff hR) (fun x hx ↦ ?_)) hm0.le
      exact pow_le_pow_left₀ (h0 x) (le_of_not_ge (fun h ↦ hx.2 ⟨hx.1, h⟩)) _
    _ = m * μ.real (T \ R) * (l / (2*A)) := by
      rw [setIntegral_const, smul_eq_mul, threshold_fourth hA hl, mul_assoc]
    _ ≤ A * (l / (2*A)) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (measureReal_mono Set.sdiff_subset) hm0.le).trans hsize)
      (by positivity)
    _ = _ := by field_simp
  rw [setIntegral_sdiff hR hi.integrableOn hsub] at hlow
  change l/2 < m * μ.real R
  linarith only [hfail, hlow, mul_le_mul_of_nonneg_left hhigh hm0.le]


/-- The selected weight controls all later test functions on its removed set. -/
theorem removed_charge {i : I} (hm : Measurable (p i))
    (h0 : ∀ x, 0 ≤ p i x) (h1 : ∀ x, p i x ≤ 1) (hm0 : 0 < M i)
    (hA : 0 < A) (hl : 0 < l) (hF : MeasurableSet F)
    (hlarge : ∀ x ∈ F, threshold A l ≤ p i x) (hmass : l/2 ≤ M i * μ.real F) :
    Charged μ p M A l F := by
  intro v hi hv V hV hbound
  have hw := weighted_integrable hm h0 h1 hi
  have ht := threshold_pos hA hl
  have hproj : M i * threshold A l * (∫ x in F, v x ∂μ) ≤ V := calc
    _ = M i * (∫ x in F, threshold A l * v x ∂μ) := by
      rw [integral_const_mul, mul_assoc]
    _ ≤ M i * (∫ x in F, p i x * v x ∂μ) := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi.const_mul _).integrableOn
        hw.integrableOn hF (fun x hx ↦ ?_)) hm0.le
      exact mul_le_mul_of_nonneg_right (hlarge x hx) (hv x)
    _ ≤ M i * (∫ x, p i x * v x ∂μ) :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hw
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (h0 x) (hv x))) hm0.le
    _ ≤ V := hbound i
  apply le_of_mul_le_mul_left _ (mul_pos hm0 ht)
  refine hproj.trans ?_
  have hcoef : 1 ≤ 2 * (M i * μ.real F) / l := by
    rw [le_div_iff₀ hl]
    linarith
  refine (le_mul_of_one_le_left hV hcoef).trans_eq ?_
  rw [← threshold_inv hA hl]
  field_simp

/-- Each failure consumes more than l/2 of the scaled measure. Induction uses
an upper bound on this quantity and does not enumerate the index type. -/
theorem select [IsFiniteMeasure μ]
    (hm : ∀ i, Measurable (p i)) (h0 : ∀ i x, 0 ≤ p i x) (h1 : ∀ i x, p i x ≤ 1)
    (hM : ∀ i, 0 < M i) (hD : ∀ i, M i ≤ D) (hA : 0 < A) (hl : 0 < l)
    (hE : MeasurableSet E) (hsize : D * μ.real E ≤ A) :
    ∃ S : Set Ω, MeasurableSet S ∧ S ⊆ E ∧ Sparse μ p M l S ∧ Charged μ p M A l (E \ S) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (A / (l/2))
  have hbudget : D * μ.real E < n * (l/2) :=
    hsize.trans_lt ((div_lt_iff₀ (by positivity)).mp hn)
  clear hn
  induction n generalizing E with
  | zero =>
    refine ⟨E, hE, Set.Subset.rfl, ?_, by rw [Set.sdiff_self]; exact charged_empty⟩
    intro i
    have hpos := mul_nonneg ((hM i).le.trans (hD i)) (measureReal_nonneg (μ := μ) (s := E))
    simp only [Nat.cast_zero, zero_mul] at hbudget
    exact (not_lt_of_ge hpos hbudget).elim
  | succ n ih =>
    by_cases h : Sparse μ p M l E
    · exact ⟨E, hE, Set.Subset.rfl, h, by rw [Set.sdiff_self]; exact charged_empty⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    let R := E ∩ {x | threshold A l ≤ p i x}
    have hR : MeasurableSet R := hE.inter (measurableSet_le measurable_const (hm i))
    have hsub : R ⊆ E := Set.inter_subset_left
    have hD0 := (hM i).le.trans (hD i)
    have hmass : l/2 < M i * μ.real R :=
      removed_mass (hm i) (h0 i) (h1 i) (hM i) hA hl hE
        ((mul_le_mul_of_nonneg_right (hD i) measureReal_nonneg).trans hsize) (lt_of_not_ge hi)
    have hcost : l/2 < D * μ.real R :=
      hmass.trans_le (mul_le_mul_of_nonneg_right (hD i) measureReal_nonneg)
    have hnext : D * μ.real (E \ R) < n * (l/2) := by
      rw [measureReal_sdiff hsub hR]
      rw [Nat.cast_succ] at hbudget
      linarith only [hbudget, hcost]
    have hsize' : D * μ.real (E \ R) ≤ A :=
      (mul_le_mul_of_nonneg_left (measureReal_mono Set.sdiff_subset) hD0).trans hsize
    obtain ⟨S, hS, hSE, hs, hc⟩ := ih (hE.diff hR) hsize' hnext
    refine ⟨S, hS, hSE.trans Set.sdiff_subset, hs, ?_⟩
    have hr := removed_charge (hm i) (h0 i) (h1 i) (hM i) hA hl hR
      (fun _ hx ↦ hx.2) hmass.le
    have hd : Disjoint R ((E \ R) \ S) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hy.1.2 hx
    have heq : E \ S = R ∪ ((E \ R) \ S) := by
      ext x
      constructor
      · intro hx
        by_cases hxR : x ∈ R
        · exact Or.inl hxR
        · exact Or.inr ⟨⟨hx.1, hxR⟩, hx.2⟩
      · rintro (hx | hx)
        · exact ⟨hsub hx, fun hxS ↦ (hSE hxS).2 hx⟩
        · exact ⟨hx.1.1, hx.2⟩
    rw [heq]
    exact hr.union hc ((hE.diff hR).diff hS) hd


/-- Uniform cover bound with respect to the original exceptional measure. -/
theorem greedy [IsFiniteMeasure μ]
    (hm : ∀ i, Measurable (p i)) (h0 : ∀ i x, 0 ≤ p i x) (h1 : ∀ i x, p i x ≤ 1)
    (hM : ∀ i, 0 < M i) (hD : ∀ i, M i ≤ D) (hA : 0 < A) (hl : 0 < l)
    (hE : MeasurableSet E) (hsize : D * μ.real E ≤ A) :
    ∃ S : Set Ω, MeasurableSet S ∧ S ⊆ E ∧
      (∀ i, M i * (∫ x in S, (p i x)^4 ∂μ) ≤ l) ∧
      ∀ v : Ω → ℝ, Integrable v μ → (∀ x, 0 ≤ v x) →
        ∀ V : ℝ, 0 ≤ V → (∀ i, M i * (∫ x, p i x * v x ∂μ) ≤ V) →
          (∫ x in E \ S, v x ∂μ) ≤ (2 * μ.real E / l) * (2*A/l)^(1/4:ℝ) * V := by
  obtain ⟨S, hS, hSE, hs, hc⟩ := select hm h0 h1 hM hD hA hl hE hsize
  exact ⟨S, hS, hSE, hs, hc.bound hA hl Set.sdiff_subset⟩

/-! ## Converting a higher moment into a mean-square charge -/

/-- The tangent estimate for a positive integer power. Its induction step
adds the nonnegative remainder (n+1) bⁿ (x−b)². -/
theorem power_tangent {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (n : ℕ) :
    ((n:ℝ)+1) * b^n * x ≤ x^(n+1) + (n:ℝ) * b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrem := mul_nonneg (mul_nonneg
      (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg hb n)) (sq_nonneg (x-b))
    have hmul := mul_le_mul_of_nonneg_right ih hx
    rw [Nat.cast_succ]
    simp only [pow_succ] at hmul ⊢
    linarith only [hmul, hrem]

/-- Jensen's inequality for one normalized weight, proved at the weighted
average itself. No positivity assumption on that average is needed. -/
theorem weighted_power {w v : Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hi : Integrable w μ) (hi₁ : Integrable (fun x ↦ w x * v x) μ)
    (hnorm : m * (∫ x, w x ∂μ) = 1) (k : ℕ) (hk : 0 < k)
    (hiₖ : Integrable (fun x ↦ w x * (v x)^k) μ) :
    (m * (∫ x, w x * v x ∂μ))^k ≤ m * (∫ x, w x * (v x)^k ∂μ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let b := m * (∫ x, w x * v x ∂μ)
  have hb : 0 ≤ b :=
    mul_nonneg hm.le (integral_nonneg (fun x ↦ mul_nonneg (hw x) (hv x)))
  have ht : (∫ x, ((n:ℝ)+1) * b^n * (w x * v x) ∂μ) ≤
      ∫ x, w x * (v x)^(n+1) + (n:ℝ) * b^(n+1) * w x ∂μ := by
    refine integral_mono (hi₁.const_mul _) (hiₖ.add (hi.const_mul _)) fun x ↦ ?_
    have h := mul_le_mul_of_nonneg_left (power_tangent (hv x) hb n) (hw x)
    change ((n:ℝ)+1) * b^n * (w x * v x) ≤
      w x * (v x)^(n+1) + (n:ℝ) * b^(n+1) * w x
    linarith only [h]
  rw [integral_const_mul, integral_add hiₖ (hi.const_mul _), integral_const_mul] at ht
  change b^(n+1) ≤ _
  calc
    _ = ((n:ℝ)+1) * b^n * b - (n:ℝ) * b^(n+1) * 1 := by rw [pow_succ]; ring
    _ = m * (((n:ℝ)+1) * b^n * (∫ x, w x * v x ∂μ) -
        (n:ℝ) * b^(n+1) * (∫ x, w x ∂μ)) := by
      rw [← hnorm]
      unfold b
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ht) hm.le


variable {X : Type*} [NormedAddCommGroup X] {f : Ω → X} {r : ℕ} {U : ℝ}

/-- The normalized weighted r-th moment bounds the second moment, even when U
is zero. It suffices that the even integer r be at least two. -/
theorem weighted_mean_square [IsFiniteMeasure μ] {w : Ω → ℝ} {m : ℝ}
    (hm : Measurable w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) (hm0 : 0 < m)
    (hnorm : m * (∫ x, w x ∂μ) = 1) (heven : Even r) (hr : 2 ≤ r)
    (hi : Integrable (fun x ↦ ‖f x‖^2) μ)
    (hir : Integrable (fun x ↦ w x * ‖f x‖^r) μ)
    (hb : m * (∫ x, w x * ‖f x‖^r ∂μ) ≤ U^r) :
    m * (∫ x, w x * ‖f x‖^2 ∂μ) ≤ U^2 := by
  obtain ⟨k, hk⟩ := heven
  have hk0 : 0 < k := by omega
  have hkr : r = 2*k := by omega
  have hw : Integrable w μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (h0 x)]
    exact h1 x
  simp only [hkr, pow_mul] at hir hb
  apply le_of_pow_le_pow_left₀ hk0.ne' (sq_nonneg _)
  exact (weighted_power hm0 h0 (fun _ ↦ sq_nonneg _) hw
    (weighted_integrable hm h0 h1 hi) hnorm k hk0 hir).trans hb

/-- Apply the uniform cover property to the energy of any Lʳ function. -/
theorem Charged.moment [IsFiniteMeasure μ] (hc : Charged μ p M A l F)
    (hm : ∀ i, Measurable (p i)) (h0 : ∀ i x, 0 ≤ p i x) (h1 : ∀ i x, p i x ≤ 1)
    (hM : ∀ i, 0 < M i) (hnorm : ∀ i, M i * (∫ x, p i x ∂μ) = 1)
    (heven : Even r) (hr : 2 ≤ r) (hf : MemLp f (r:ENNReal) μ)
    (hb : ∀ i, M i * (∫ x, p i x * ‖f x‖^r ∂μ) ≤ U^r) :
    (∫ x in F, ‖f x‖^2 ∂μ) ≤ (2 * μ.real F / l) * (2*A/l)^(1/4:ℝ) * U^2 := by
  have h2 : MemLp f ((2:ℕ):ENNReal) μ := hf.mono_exponent (by exact_mod_cast hr)
  have hi := h2.integrable_norm_pow (by norm_num)
  have hir := hf.integrable_norm_pow (by omega)
  refine hc _ hi (fun _ ↦ sq_nonneg _) _ (sq_nonneg U) fun i ↦ ?_
  exact weighted_mean_square (hm i) (h0 i) (h1 i) (hM i) (hnorm i) heven hr hi
    (weighted_integrable (hm i) (h0 i) (h1 i) hir) (hb i)

/-- The same measurable remainder works for all positive even moments r ≥ 2
and all functions with the corresponding weighted moment bound. -/
theorem greedy_moment [IsFiniteMeasure μ]
    (hm : ∀ i, Measurable (p i)) (h0 : ∀ i x, 0 ≤ p i x) (h1 : ∀ i x, p i x ≤ 1)
    (hM : ∀ i, 0 < M i) (hD : ∀ i, M i ≤ D)
    (hnorm : ∀ i, M i * (∫ x, p i x ∂μ) = 1) (hA : 0 < A) (hl : 0 < l)
    (hE : MeasurableSet E) (hsize : D * μ.real E ≤ A) :
    ∃ S : Set Ω, MeasurableSet S ∧ S ⊆ E ∧
      (∀ i, M i * (∫ x in S, (p i x)^4 ∂μ) ≤ l) ∧
      ∀ (r : ℕ), Even r → 2 ≤ r → ∀ f : Ω → X, MemLp f (r:ENNReal) μ →
      ∀ U : ℝ, (∀ i, M i * (∫ x, p i x * ‖f x‖^r ∂μ) ≤ U^r) →
        (∫ x in E \ S, ‖f x‖^2 ∂μ) ≤ (2 * μ.real E / l) * (2*A/l)^(1/4:ℝ) * U^2 := by
  obtain ⟨S, hS, hSE, hs, hc⟩ := select hm h0 h1 hM hD hA hl hE hsize
  refine ⟨S, hS, hSE, hs, ?_⟩
  intro r heven hr f hf U hb
  refine (hc.moment hm h0 h1 hM hnorm heven hr hf hb).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (measureReal_mono Set.sdiff_subset) (by norm_num)) hl.le) (by positivity)) (sq_nonneg _)

end HyperbolicCross.Greedy

