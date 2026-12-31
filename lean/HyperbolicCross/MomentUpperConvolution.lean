import HyperbolicCross.MomentUpperDefs
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Interpolation of a reproducing kernel

For a continuous kernel with integral norm at most L and maximum modulus
at most U, Hölder controls evaluation of a reproduced function by
L^(1−1/q) U^(1/q) times the q-norm. The endpoint q=1 uses only U.
-/

open MeasureTheory

noncomputable section

namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι] {p q L U : ℝ} {K f : (ι → UnitAddCircle) → ℂ}

private theorem kernel_conjugate_norm (hpq : p.HolderConjugate q)
    (hK : Continuous K) (hL : (∫ x, ‖K x‖ ∂torusMeasure ι) ≤ L)
    (hU : ∀ x, ‖K x‖ ≤ U) :
    (∫ x, ‖K x‖ ^ p ∂torusMeasure ι) ^ (1 / p) ≤ L ^ (1 - 1 / q) * U ^ (1 / q) := by
  let μ := torusMeasure ι
  have hp := (Real.holderConjugate_iff.mp hpq).1
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hL₀ : 0 ≤ L := (integral_nonneg (fun _ => norm_nonneg _)).trans hL
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have he : 1 / p = 1 - 1 / q := by
    simp only [one_div]
    linarith only [hpq.inv_add_inv_eq_one]
  have he' : (p - 1) * (1 / p) = 1 / q := by
    rw [sub_mul, one_mul, mul_one_div, div_self hp₀.ne']
    linarith only [he]
  have hi : Integrable (fun x => ‖K x‖) μ :=
    hK.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : Integrable (fun x => ‖K x‖ ^ p) μ :=
    (hK.norm.rpow_const (fun _ => Or.inr hp₀.le)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm : (∫ x, ‖K x‖ ^ p ∂μ) ≤ L * U ^ (p - 1) := by
    refine (integral_mono hi' (hi.mul_const (U ^ (p - 1))) ?_).trans ?_
    · intro x
      have h := Real.rpow_add_of_nonneg (norm_nonneg (K x)) zero_le_one (sub_nonneg.mpr hp.le)
      rw [add_sub_cancel, Real.rpow_one] at h
      change ‖K x‖ ^ p ≤ _
      rw [h]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hU x)
        (sub_nonneg.mpr hp.le)) (norm_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hL (by positivity)
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hm
    (by positivity : 0 ≤ 1 / p)).trans_eq ?_
  rw [Real.mul_rpow hL₀ (by positivity), ← Real.rpow_mul hU₀, he', he]

/-- Evaluation from the translated kernel, including the endpoint q=1. -/
theorem convolution_bound (hK : Continuous K) (hL : (∫ x, ‖K x‖ ∂torusMeasure ι) ≤ L)
    (hU : ∀ x, ‖K x‖ ≤ U) (hf : Continuous f) (hq : 1 ≤ q) (x : ι → UnitAddCircle)
    (he : (∫ y, K (x - y) * f y ∂torusMeasure ι) = f x) :
    ‖f x‖ ≤ L ^ (1 - 1 / q) * U ^ (1 / q) *
      (∫ y, ‖f y‖ ^ q ∂torusMeasure ι) ^ (1 / q) := by
  let μ := torusMeasure ι
  let g (y : ι → UnitAddCircle) := K (x - y)
  have hg : Continuous g := hK.comp (continuous_const.sub continuous_id)
  have hb : ‖f x‖ ≤ ∫ y, ‖g y‖ * ‖f y‖ ∂μ := by
    rw [← he]
    simpa only [norm_mul] using norm_integral_le_integral_norm (μ := μ) (fun y => g y * f y)
  refine hb.trans ?_
  rcases hq.eq_or_lt with h | h
  · subst q
    rw [div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.rpow_one]
    simp only [Real.rpow_one]
    rw [← integral_const_mul]
    exact integral_mono
      ((hg.norm.mul hf.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul hf.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun y => mul_le_mul_of_nonneg_right (hU (x - y)) (norm_nonneg (f y)))
  · have hpq := (Real.HolderConjugate.conjExponent h).symm
    have hh := integral_mul_norm_le_Lp_mul_Lq (μ := μ) hpq
      (hg.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    have hneg : μ.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular μ
    have hgL : (∫ y, ‖g y‖ ∂μ) ≤ L := by
      unfold g
      rw [integral_sub_left_eq_self (fun y => ‖K y‖) μ x]
      exact hL
    exact hh.trans (mul_le_mul_of_nonneg_right
      (kernel_conjugate_norm hpq hg hgL (fun y => hU (x - y)))
      (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _))

end HyperbolicCross.Kernel
