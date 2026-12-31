import HyperbolicCross.DimensionSpace
import HyperbolicCross.DimensionCount
import HyperbolicCross.MomentLowerScale

/-!
# Dimension of the hyperbolic cross

Both counts hold from bandwidth one onwards. Their constants depend only on
the dimension. Every injective sample map must have at least this dimension
many distinct evaluation points.
-/

open Module

noncomputable section

namespace HyperbolicCross

def dimensionFactor (h : ℕ) : ℝ := 2 * Moments.gridFactor h ^ h * 2 ^ (h + 1)

theorem dimensionFactor_one (h : ℕ) : 1 ≤ dimensionFactor h := by
  unfold dimensionFactor
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (Moments.gridFactor_one h)))
    (one_le_pow₀ (by norm_num))

variable {h N m : ℕ} {W : Finset (Axes h → UnitAddCircle)} {B : ℝ}

/-- The disjoint positive boxes give the lower count. -/
theorem dimension_lower (h : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * (1 + Real.log N) ^ h ≤
      dimensionFactor h * (Energy.spectrum (Axes h) N).card := by
  let L := Nat.log 2 N
  let K := L / (2 * 1 * (h + 1))
  obtain ⟨hl, hu, _⟩ := Moments.dyadic_level hN
  obtain ⟨_, _, _, hs, hc⟩ := Moments.grid_parameters h hN (le_refl (1 : ℝ))
  have hs' : 2 * 1 * h * K ≤ L := by simpa only [Nat.ceil_one] using hs
  have hc' : 1 + Real.log N ≤ Moments.gridFactor h * ((K : ℝ) + 1) := by
    simpa only [div_one, Nat.ceil_one] using hc
  have hg : ((K : ℝ) + 1) ^ h * 2 ^ L ≤
      (2 : ℝ) ^ (h + 1) * (Energy.spectrum (Axes h) N).card := by
    exact_mod_cast Energy.grid_card_lower hs' hl
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hA := zero_lt_one.trans_le (Moments.gridFactor_one h)
  calc
    _ ≤ (2 * (2 : ℝ) ^ L) * (Moments.gridFactor h * ((K : ℝ) + 1)) ^ h :=
      mul_le_mul hu (pow_le_pow_left₀ (by positivity) hc' h) (by positivity) (by positivity)
    _ = 2 * Moments.gridFactor h ^ h * (((K : ℝ) + 1) ^ h * 2 ^ L) := by
      rw [mul_pow (Moments.gridFactor h)]
      ring
    _ ≤ 2 * Moments.gridFactor h ^ h *
        (2 ^ (h + 1) * (Energy.spectrum (Axes h) N).card) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by rw [dimensionFactor, mul_assoc (2 * _)]

/-- Grouping by the free dyadic levels gives the upper count. -/
theorem dimension_upper (h : ℕ) (hN : 1 ≤ N) :
    ((Energy.spectrum (Axes h) N).card : ℝ) ≤
      (2 ^ h * 4 ^ (h + 1)) * (N : ℝ) * (1 + Real.log N) ^ h := by
  let L := Nat.log 2 N
  have hpow : (2 : ℝ) ^ L ≤ (N : ℝ) := by
    exact_mod_cast (Moments.dyadic_level hN).1
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hn : (L : ℝ) + 1 ≤ 2 * (1 + Real.log N) := by
    have hh := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) L)
    linarith
  calc
    _ ≤ ((L : ℝ) + 1) ^ h * ((4 : ℝ) ^ (h + 1) * N) := by
      exact_mod_cast Energy.grid_card_upper h N
    _ ≤ (2 * (1 + Real.log N)) ^ h * ((4 : ℝ) ^ (h + 1) * N) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn h) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Two-sided comparison for the dimension itself. -/
theorem dimension_bounds (h : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * (1 + Real.log N) ^ h ≤
        dimensionFactor h * (finrank ℂ (crossSpace (Axes h) N) : ℝ) ∧
      (finrank ℂ (crossSpace (Axes h) N) : ℝ) ≤
        (2 ^ h * 4 ^ (h + 1)) * (N : ℝ) * (1 + Real.log N) ^ h := by
  rw [Energy.cross_finrank]
  exact ⟨dimension_lower h hN, dimension_upper h hN⟩

theorem dimension_of_injective (hN : 1 ≤ N)
    (hi : Function.Injective (Energy.sampleMap N W)) (hw : W.card ≤ m) :
    (N : ℝ) * (1 + Real.log N) ^ h ≤ dimensionFactor h * m := by
  refine (dimension_lower h hN).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Energy.spectrum_card_of_injective hi).trans hw))
    (zero_le_one.trans (dimensionFactor_one h))

theorem CNorms.dimension_bound (hW : CNorms N W B) (hN : 1 ≤ N) (hw : W.card ≤ m) :
    (N : ℝ) * (1 + Real.log N) ^ h ≤ dimensionFactor h * m :=
  dimension_of_injective hN hW.injective hw

theorem Norms.dimension_bound (hW : Norms N W B) (hN : 1 ≤ N) (hw : W.card ≤ m) :
    (N : ℝ) * (1 + Real.log N) ^ h ≤ dimensionFactor h * m :=
  hW.complex.dimension_bound hN hw

theorem Norms.bandwidth_le_card (hW : Norms N W B) : N ≤ W.card :=
  (Energy.bandwidth_le_card h N).trans hW.spectrum_card

end HyperbolicCross
