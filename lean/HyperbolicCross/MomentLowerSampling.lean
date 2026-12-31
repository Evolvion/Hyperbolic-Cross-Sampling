import HyperbolicCross.Dimension
import HyperbolicCross.MomentLower

/-!
# Sampling lower bound by translation and moments

The q-th moment gives a bound for one common translate. We use the same
real order q = 1+log(m/N) in every dimension. The dimension estimate absorbs
the factor with exponent 1/q that remains after the translation argument.
-/

open MeasureTheory Finset

noncomputable section

namespace HyperbolicCross

variable {N m h : ℕ} {q B : ℝ}

/-- The sampling set admits a translate on which the sum of q-th powers
is no larger than the Haar average of that sum. -/
theorem moment_translate {ι : Type} [Fintype ι] (W : Finset (ι → UnitAddCircle))
    {f : (ι → UnitAddCircle) → ℂ} (hf : Continuous f) (hq : 1 ≤ q) :
    ∃ z, (∑ w ∈ W, ‖f (w + z)‖ ^ q) ≤
      W.card * (∫ x, ‖f x‖ ^ q ∂torusMeasure ι) := by
  let F (x) := ‖f x‖ ^ q
  have hc : Continuous F := hf.norm.rpow_const (fun _ => Or.inr (by linarith))
  have hi : Integrable F (torusMeasure ι) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨z, hz⟩ := exists_le_average (μ := torusMeasure ι) (f := fun z => ∑ w ∈ W, F (w + z))
    (NeZero.ne _) (integrable_finsetSum _ (fun w _ => hi.comp_add_left w))
  rw [average_eq_integral, integral_finsetSum W (fun w _ => hi.comp_add_left w)] at hz
  simp_rw [integral_add_left_eq_self (μ := torusMeasure ι) F] at hz
  rw [sum_const, nsmul_eq_mul] at hz
  exact ⟨z, hz⟩

/-- Norming against that translate controls the value at the origin. -/
theorem Norms.integral_bound {ι : Type} [Fintype ι] {W : Finset (ι → UnitAddCircle)}
    (hW : Norms N W B) (hw : W.card ≤ m) {f : (ι → UnitAddCircle) → ℂ}
    (hf : f ∈ crossSpace ι N) (hq : 1 ≤ q) :
    ‖f 0‖ ≤ B * ((m : ℝ) * (∫ x, ‖f x‖ ^ q ∂torusMeasure ι)) ^ (1 / q) := by
  let I := ∫ x, ‖f x‖ ^ q ∂torusMeasure ι
  have hi : 0 ≤ I := integral_nonneg (fun _ => by positivity)
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨z, hz⟩ := moment_translate W (Energy.cross_continuous hf) hq
  have hs (w) (hmem : w ∈ W) : ‖f (w + z)‖ ≤ ((m : ℝ) * I) ^ (1 / q) := by
    have hu : ‖f (w + z)‖ ^ q ≤ (m : ℝ) * I :=
      (single_le_sum (f := fun w => ‖f (w + z)‖ ^ q) (fun _ _ => by positivity) hmem).trans
        (hz.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hi))
    have hh := Real.rpow_le_rpow (by positivity) hu (show 0 ≤ 1 / q by positivity)
    rwa [one_div, Real.rpow_rpow_inv (norm_nonneg _) hq'.ne', ← one_div] at hh
  simpa only [neg_add_cancel] using hW.complex _ (translate_mem z hf)
    (((m : ℝ) * I) ^ (1 / q)) (by positivity) hs (-z)

variable {W : Finset (Axes h → UnitAddCircle)}

/-- The moment obstruction before choosing q. -/
theorem Norms.moment_bound (hW : Norms N W B) (hw : W.card ≤ m) (hN : 1 ≤ N)
    (hq : 1 ≤ q) :
    (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q)) ≤
      Moments.lowerConstant h * ((m : ℝ) / N) ^ (1 / q) * B := by
  obtain ⟨f, hf, _, _, hpos, hlower⟩ := moment_lower (h := h) hN hq
  let I := ∫ x, ‖f x‖ ^ q ∂torusMeasure (Axes h)
  have hi : 0 < I := hpos
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc := Moments.lowerConstant_pos h
  have hu := hW.integral_bound hw hf hq
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) ^ (1 / q) * I ^ (1 / q) by positivity)
  rw [mul_right_comm]
  refine hlower.trans ((mul_le_mul_of_nonneg_left hu hc.le).trans_eq ?_)
  rw [Real.mul_rpow (by positivity : 0 ≤ (m : ℝ)) hi.le,
    Real.div_rpow (by positivity : 0 ≤ (m : ℝ)) hn.le]
  field_simp

/-- Explicit comparison constant in the translation-based proof. -/
def momentSamplingConstant (h : ℕ) : ℝ :=
  Moments.lowerConstant h * dimensionFactor h * (Real.exp 1) ^ 2

theorem momentSamplingConstant_pos (h : ℕ) : 0 < momentSamplingConstant h := by
  have hc := Moments.lowerConstant_pos h
  have hd := zero_lt_one.trans_le (dimensionFactor_one h)
  unfold momentSamplingConstant
  positivity

/-- An independent route from the moment and dimension estimates to the
sampling lower bound. Injectivity supplies the required minimum sample count. -/
theorem Norms.moment_sampling (hW : Norms N W B) (hw : W.card ≤ m) (hN : 1 ≤ N) :
    (1 + Real.log N / (1 + Real.log ((m : ℝ) / N))) ^ h ≤
      momentSamplingConstant h * B := by
  let r := (m : ℝ) / N
  let q := 1 + Real.log r
  let X := 1 + Real.log N / q
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : 1 ≤ r := (one_le_div hn).mpr (by exact_mod_cast hW.bandwidth_le_card.trans hw)
  have hr' := zero_lt_one.trans_le hr
  have hq : 1 ≤ q := le_add_of_nonneg_right (Real.log_nonneg hr)
  have hq' := zero_lt_one.trans_le hq
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hx : 0 < X := by unfold X; positivity
  have hc := Moments.lowerConstant_pos h
  have hd := dimensionFactor_one h
  have hd' := zero_lt_one.trans_le hd
  have hB : 0 ≤ B := by
    have hh := hW (fun _ => 0) (by simp only [Complex.ofReal_zero]; exact Submodule.zero_mem _)
      1 zero_le_one (fun _ _ => by simp) 0
    simpa only [abs_zero, mul_one] using hh
  have hratio : r ^ (1 / q) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hr', Real.exp_le_exp, ← mul_div_assoc, mul_one,
      div_le_iff₀ hq', one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hcount : X ^ h ≤ dimensionFactor h * r := by
    refine (pow_le_pow_left₀ hx.le
      (show X ≤ 1 + Real.log N from add_le_add le_rfl (div_le_self hlog hq)) h).trans ?_
    unfold r
    rw [← mul_div_assoc, le_div_iff₀ hn, mul_comm]
    exact hW.dimension_bound hN hw
  have hrem : (X ^ h) ^ (1 / q) ≤ dimensionFactor h * Real.exp 1 := by
    refine (Real.rpow_le_rpow (by positivity) hcount (by positivity)).trans ?_
    rw [Real.mul_rpow hd'.le hr'.le]
    exact mul_le_mul (Real.rpow_le_self_of_one_le hd ((div_le_iff₀ hq').mpr (by simpa)))
      hratio (by positivity) hd'.le
  have hm : (X ^ h) ^ (1 - 1 / q) ≤ Moments.lowerConstant h * Real.exp 1 * B := by
    rw [← Real.rpow_natCast_mul hx.le]
    exact (hW.moment_bound hw hN hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hc.le) hB)
  change X ^ h ≤ _
  calc
    _ = (X ^ h) ^ (1 - 1 / q) * (X ^ h) ^ (1 / q) := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    _ ≤ (Moments.lowerConstant h * Real.exp 1 * B) * (dimensionFactor h * Real.exp 1) :=
      mul_le_mul hm hrem (by positivity) (by positivity)
    _ = _ := by unfold momentSamplingConstant; ring

end HyperbolicCross
