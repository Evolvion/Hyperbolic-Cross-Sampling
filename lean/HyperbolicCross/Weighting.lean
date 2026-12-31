import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The sampling argument on a compact probability group. Rows measure *pair*
overlap. Weighting each atom by the reciprocal of one plus its row cost
retains every atom and controls all of the sample values simultaneously.
-/

noncomputable section
namespace HyperbolicCross

open Finset MeasureTheory
variable {I X : Type} [Fintype I] [DecidableEq I]

/-- Row at a point. Only off-diagonal products enter. -/
def row (p : I → X → ℝ) (i : I) (x : X) : ℝ :=
  ∑ j ∈ univ.erase i, p i x * p j x

/-- This quantity is unchanged if one regroups the sample and shape sums. -/
def energy (p : I → X → ℝ) (x : X) : ℝ := ∑ i, row p i x

theorem row_nonneg {p : I → X → ℝ} (hp : ∀ i x, 0 ≤ p i x) (i : I) (x : X) :
    0 ≤ row p i x :=
  sum_nonneg fun j _ => mul_nonneg (hp i x) (hp j x)

theorem energy_nonneg {p : I → X → ℝ} (hp : ∀ i x, 0 ≤ p i x) (x : X) :
    0 ≤ energy p x :=
  sum_nonneg fun i _ => row_nonneg hp i x

/-- An index maximizing the weighted amplitude controls the *entire* weighted square sum. -/
theorem weighted_max [Nonempty I] {p : I → X → ℝ}
    (hp : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i x, p i x ≤ 1) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (x : X) :
    ∃ i, (∑ j, c j * (p j x)^2) ≤ c i * (1 + row p i x) := by
  obtain ⟨i, hi, hmax⟩ := univ.exists_max_image (fun j => c j * p j x) univ_nonempty
  refine ⟨i, ?_⟩
  rw [← add_sum_erase _ _ hi, row, mul_add, mul_one, mul_sum]
  refine add_le_add (mul_le_of_le_one_right (hc i) ?_) (sum_le_sum fun j _ => ?_)
  · nlinarith [hp i x, hp1 i x]
  · rw [pow_two, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmax j (mem_univ j)) (hp j x)

/-- Without reweighting, the excess over one is bounded by the collision energy. -/
theorem raw_max [Nonempty I] {p : I → X → ℝ}
    (hp : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i x, p i x ≤ 1) (x : X) :
    (∑ i, p i x ^ 2) ≤ 1 + energy p x := by
  obtain ⟨i, hi⟩ := weighted_max hp hp1 (fun _ => 1) (fun _ => zero_le_one) x
  simp only [one_mul] at hi
  exact hi.trans (add_le_add_right
    (single_le_sum (f := fun j => row p j x) (fun j _ => row_nonneg hp j x) (mem_univ i)) _)

omit [DecidableEq I] in
/-- Finite Jensen inequality by supporting lines, without a positivity condition on card. -/
theorem reciprocal_sum (R : I → ℝ) (hR : ∀ i, 0 ≤ R i) {a : ℝ} (ha : 0 ≤ a)
    (budget : ∑ i, R i ≤ (Fintype.card I : ℝ) * a) :
    (Fintype.card I : ℝ) ≤ (∑ i, (1 + R i)⁻¹) * (1 + a) := by
  have hp : 0 < 1 + a := by linarith
  have tangent : ∀ i, 1 + 2*a - R i ≤ (1 + R i)⁻¹ * (1 + a)^2 := by
    intro i
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith [hR i] : 0 < 1 + R i)]
    nlinarith [sq_nonneg (a - R i)]
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ => tangent i)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul] at hs
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith [hs]

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem integrable_compact_real {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem energy_continuous {p : I → X → ℝ} (hc : ∀ i, Continuous (p i)) :
    Continuous (energy p) := by
  unfold energy row
  fun_prop

theorem energy_integral {p : I → X → ℝ} (hc : ∀ i, Continuous (p i)) {a : ℝ}
    (hav : ∀ i, (∑ j ∈ univ.erase i, ∫ x, p i x * p j x ∂μ) ≤ a) :
    ∫ x, energy p x ∂μ ≤ (Fintype.card I : ℝ) * a := by
  unfold energy row
  rw [integral_finsetSum _ (fun i _ => integrable_compact_real (by fun_prop))]
  have bound := sum_le_card_nsmul (univ : Finset I)
      (fun i => ∫ x, ∑ j ∈ univ.erase i, p i x * p j x ∂μ) a (by
        intro i _
        rw [integral_finsetSum (f := fun j x => p i x * p j x) _
          (fun j _ => integrable_compact_real ((hc i).mul (hc j)))]
        exact hav i)
  rwa [card_univ, nsmul_eq_mul] at bound


/-- The superlevel set has small measure regardless of how its components are arranged. -/
theorem visible_volume [Nonempty I] {p : I → X → ℝ} (hc : ∀ i, Continuous (p i))
    (hp : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i x, p i x ≤ 1) {a : ℝ}
    (hav : ∀ i, (∑ j ∈ univ.erase i, ∫ x, p i x * p j x ∂μ) ≤ a) :
    μ.real {x | 2 < ∑ i, p i x^2} ≤ (Fintype.card I : ℝ) * a := by
  let E := {x | 2 < ∑ i, p i x^2}
  have he : MeasurableSet E := (isOpen_lt continuous_const
    (show Continuous (fun x => ∑ i, p i x ^ 2) by fun_prop)).measurableSet
  have int : Integrable (energy p) μ := integrable_compact_real (energy_continuous hc)
  calc
    μ.real E = ∫ _ in E, (1:ℝ) ∂μ := by simp
    _ ≤ ∫ x in E, energy p x ∂μ := by
      refine setIntegral_mono_on (integrable_const 1).integrableOn int.integrableOn he ?_
      intro x hx
      change 2 < ∑ i, p i x^2 at hx
      linarith [raw_max hp hp1 x]
    _ ≤ ∫ x, energy p x ∂μ :=
      setIntegral_le_integral int (Filter.Eventually.of_forall (energy_nonneg hp))
    _ ≤ _ := energy_integral hc hav

variable [AddGroup X] [ContinuousAdd X] [MeasurableAdd X] [μ.IsAddLeftInvariant]

/-- A common translation with small total collision energy on any fixed sampling set. -/
theorem translate_average {p : I → X → ℝ} (hc : ∀ i, Continuous (p i)) {a : ℝ}
    (hav : ∀ i, (∑ j ∈ univ.erase i, ∫ x, p i x * p j x ∂μ) ≤ a) (W : Finset X) :
    ∃ z, (∑ i, ∑ w ∈ W, row p i (w + z)) ≤ (Fintype.card I : ℝ) * (W.card * a) := by
  have cont := energy_continuous hc
  have H : ∀ w : X, Integrable (fun z => energy p (w + z)) μ :=
    fun w => integrable_compact_real (cont.comp (continuous_const.add continuous_id))
  obtain ⟨z, hz⟩ := exists_le_average (μ := μ) (f := fun z => ∑ w ∈ W, energy p (w + z))
    (by exact NeZero.ne _) (integrable_finsetSum _ (fun w _ => H w))
  rw [average_eq_integral, integral_finsetSum W (fun w _ => H w)] at hz
  simp_rw [integral_add_left_eq_self (μ := μ) (energy p)] at hz
  rw [sum_const, nsmul_eq_mul] at hz
  refine ⟨z, ?_⟩
  rw [sum_comm]
  change ∑ w ∈ W, energy p (w+z) ≤ _
  exact hz.trans ((mul_le_mul_of_nonneg_left (energy_integral hc hav)
    (Nat.cast_nonneg W.card)).trans_eq (by ring))


/-- The collision estimate gives positive weights on every shape and an explicit peak. -/
theorem weighted_peak [Nonempty I] {p : I → X → ℝ} (hc : ∀ i, Continuous (p i))
    (hp : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i x, p i x ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (hav : ∀ i, (∑ j ∈ univ.erase i, ∫ x, p i x * p j x ∂μ) ≤ a) (W : Finset X) :
    ∃ (z : X) (c : I → ℝ), (∀ i, 0 < c i) ∧
      (∀ w ∈ W, (∑ i, c i * p i (w+z)^2) ≤ 1) ∧
      (Fintype.card I : ℝ) ≤ (∑ i, c i) * (1 + W.card * a) := by
  obtain ⟨z, hz⟩ := translate_average hc hav W
  let R (i : I) := ∑ w ∈ W, row p i (w + z)
  have hR : ∀ i, 0 ≤ R i := fun i => sum_nonneg fun w _ => row_nonneg hp i (w+z)
  let c (i : I) := (1 + R i)⁻¹
  have pos : ∀ i, 0 < c i := fun i => inv_pos.mpr (by linarith [hR i])
  refine ⟨z, c, pos, ?_, reciprocal_sum R hR (by positivity) hz⟩
  intro w hw
  obtain ⟨i, hi⟩ := weighted_max hp hp1 c (fun j => (pos j).le) (w + z)
  have hr : row p i (w + z) ≤ R i :=
    single_le_sum (f := fun w => row p i (w+z)) (fun v _ => row_nonneg hp i (v+z)) hw
  exact hi.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hr 1) (pos i).le).trans_eq
    (inv_mul_cancel₀ (by linarith [hR i])))

end HyperbolicCross

