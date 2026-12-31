import HyperbolicCross.EnergyAxes
import HyperbolicCross.EnergyStep
import HyperbolicCross.Fourth

/-!
# Mean-square propagation on the actual product torus

This step uses the small-set exponential circle bound. The projection
estimate follows from the fourth-moment inequality proved in this library.
-/

open MeasureTheory HyperbolicCross.Propagation

noncomputable section
namespace HyperbolicCross.Energy

/-- In every finite dimension the estimate is uniform over all f, N, and E. -/
theorem mean_square (d : ℕ) {C : ℝ} (hc : 0 < C) (hR : CircleInput C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = d →
      Estimate ι ((1/16:ℝ)^(d+1)) A := by
  induction d with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro ι _ hi
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hi
    intro N hn f hf E hE he
    exact estimate_empty ι N hn f hf E hE (he.trans (by norm_num))
  | succ d ih =>
    obtain ⟨A, hA, hih⟩ := ih
    let P := (2:ℝ)^d * Packing.envelope d ratio
    have hp : 0 ≤ P := mul_nonneg (by positivity)
      (Packing.envelope_pos d ratio_pos.le ratio_lt).le
    have hP : Fourth (Fin d) P := fourth_bound d
    have hstep := propagate (by positivity : 0 < (1/16:ℝ)^(d+1)) hp hA.le hc hR hP
      (hih (Fin d) (Fintype.card_fin d))
    refine ⟨_, stepConstant_pos (rowConstant_pos (by positivity : 0 ≤ 2*C)).le
      (show 0 ≤ 2*P by positivity) hA.le, ?_⟩
    intro ι _ hi
    rw [pow_succ _ (d+1), ← div_eq_mul_one_div]
    exact hstep.reindex (Fintype.equivOfCardEq (by simp [hi]))

end HyperbolicCross.Energy
