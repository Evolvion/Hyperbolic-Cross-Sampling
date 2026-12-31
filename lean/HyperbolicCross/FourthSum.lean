import HyperbolicCross.FourthDefs
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm


/-!
# Summing products of dyadic Fourier bands

Minkowski's inequality puts the norms outside the finite sums. Symmetry and
the geometric row bound then control the full quadratic form by the total
band energy, uniformly in the number of bands.
-/

open MeasureTheory Finset
noncomputable section
namespace HyperbolicCross.Energy

private theorem sqrt_mass_eq {ι : Type} [Fintype ι] {f : (ι → UnitAddCircle) → ℂ}
    (hf : Continuous f) :
    Real.sqrt (mass f) = lpNorm f 2 (torusMeasure ι) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, Real.sqrt_eq_rpow, mass, one_div, ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]

/-- Minkowski's inequality in the squared-energy convention of the Fourier blocks. -/
theorem mass_sum {ι : Type} [Fintype ι] {α : Type} (s : Finset α)
    (g : α → (ι → UnitAddCircle) → ℂ) (hc : ∀ a ∈ s, Continuous (g a)) :
    Real.sqrt (mass (fun x ↦ ∑ a ∈ s, g a x)) ≤ ∑ a ∈ s, Real.sqrt (mass (g a)) := by
  have hm : ∀ a ∈ s, MemLp (g a) 2 (torusMeasure ι) :=
    fun a ha ↦ (hc a ha).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [sqrt_mass_eq (continuous_finsetSum s hc)]
  have he : (fun x ↦ ∑ a ∈ s, g a x) = ∑ a ∈ s, g a :=
    funext fun x ↦ (Finset.sum_apply x s g).symm
  rw [he]
  refine (lpNorm_sum_le hm (by norm_num)).trans_eq ?_
  exact sum_congr rfl fun a ha ↦ (sqrt_mass_eq (hc a ha)).symm

/-- Symmetric Schur estimate for arbitrary real weights. -/
theorem row_schur {d : ℕ} (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, ratio ^ Packing.gap a b * (v a * v b)) ≤
      Packing.envelope d ratio * (∑ a ∈ S, (v a)^2) := by
  let B (a b : Fin d → ℕ) := ratio ^ Packing.gap a b * (v a)^2
  have hsum : (∑ a ∈ S, ∑ b ∈ S, B a b) ≤
      Packing.envelope d ratio * (∑ a ∈ S, (v a)^2) := by
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    unfold B
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (Packing.geometric_shapes ratio_pos.le ratio_lt a S) (sq_nonneg _)
  have he : (2:ℝ) * (∑ a ∈ S, ∑ b ∈ S, ratio ^ Packing.gap a b * (v a * v b)) ≤
      (∑ a ∈ S, ∑ b ∈ S, B a b) + (∑ a ∈ S, ∑ b ∈ S, B b a) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun b _ ↦ ?_
    have hgap : Packing.gap b a = Packing.gap a b :=
      sum_congr rfl fun _ _ ↦ Nat.add_comm _ _
    unfold B
    rw [hgap]
    linarith only [mul_nonneg (pow_nonneg ratio_pos.le (Packing.gap a b))
      (sq_nonneg (v a - v b))]
  rw [sum_comm (f := B)] at hsum he
  linarith only [he, hsum]

end HyperbolicCross.Energy

