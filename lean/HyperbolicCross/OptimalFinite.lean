import HyperbolicCross.Dimension
import HyperbolicCross.FiniteObstruction
import HyperbolicCross.OptimalLoss

/-!
# The dimension and the two finite obstructions

These statements use the dyadic height and the two optimal constants
exactly as they appear in the paper.
-/

open Module Real

noncomputable section

namespace HyperbolicCross.Optimal

variable {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]
  {p : I → (ι → UnitAddCircle) → ℝ} {N : ℕ} {α b : ℝ}

/-- The two inequalities of Proposition 4, including infinite sampling loss. -/
theorem finite_obstruction (H : PeakFamily N α p) (m : ℕ) (hb : b < 1) :
    ENNReal.ofReal ((Fintype.card I : ℝ) / (1 + (m:ℝ)*α)) ≤
      Recovery.normingLoss ι N m ∧
    ((Fintype.card I : ℝ) * α ≤ b → (Fintype.card I : ℝ) / 2 ≤ missingLoss ι N b) := by
  refine ⟨le_norming ?_, fun h => (missing_controls ι N hb).finite_obstruction H h⟩
  rintro B ⟨W, hw, hW⟩
  exact hW.real.finite_obstruction hw H

/-- Two-sided bounds for the complex dimension using H = 1 + floor(log₂ N). -/
theorem dimension_height (h : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Volume.height N ^ h ≤
        (2 ^ h * dimensionFactor h) * (finrank ℂ (crossSpace (Axes h) N) : ℝ) ∧
      (finrank ℂ (crossSpace (Axes h) N) : ℝ) ≤
        Volume.height N ^ h * (4 ^ (h+1) * (N : ℝ)) := by
  rw [Energy.cross_finrank]
  constructor
  · have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast (Moments.dyadic_level hN).1
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    have hheight : Volume.height N ≤ 2 * (1 + log N) := by
      unfold Volume.height
      have hh := mul_le_mul_of_nonneg_right
        (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9])
        (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
      linarith
    have hpos := zero_le_one.trans (Volume.height_one N)
    calc
      _ ≤ (N : ℝ) * (2 * (1 + log N)) ^ h :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hheight h) (by positivity)
      _ = 2 ^ h * ((N : ℝ) * (1 + log N) ^ h) := by rw [mul_pow]; ring
      _ ≤ _ := by
        rw [mul_assoc (2 ^ h : ℝ)]
        exact mul_le_mul_of_nonneg_left (dimension_lower h hN) (by positivity)
  · unfold Volume.height
    rw [add_comm]
    exact_mod_cast Energy.grid_card_upper h N

end HyperbolicCross.Optimal
