import HyperbolicCross.MomentLowerGrid
import HyperbolicCross.MomentLowerScale

/-!
# Uniform lower bound for the Nikol'skii ratio

For every real order q ≥ 1 and every bandwidth N ≥ 1 the construction gives
a nonnegative real polynomial, viewed also in the complex Fourier span.
The witness attains its maximum at zero and has positive q-th moment.
-/

open MeasureTheory

noncomputable section

namespace HyperbolicCross
namespace Moments

/-- A real, nonnegative witness suitable for the sampling inequality. -/
theorem real_witness {h N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 1 ≤ q) :
    ∃ F : (Axes h → UnitAddCircle) → ℝ, (fun x => (F x : ℂ)) ∈ crossSpace (Axes h) N ∧
      Continuous F ∧ 0 < F 0 ∧ (∀ x, 0 ≤ F x ∧ F x ≤ F 0) ∧
      0 < (∫ x, F x ^ q ∂torusMeasure (Axes h)) ∧
      (N : ℝ) ^ (1 / q) * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q)) *
        (∫ x, F x ^ q ∂torusMeasure (Axes h)) ^ (1 / q) ≤ lowerConstant h * F 0 := by
  let L := Nat.log 2 N
  let t := ⌈q⌉₊
  let K := L / (2 * t * (h + 1))
  let F := layer h K L t
  obtain ⟨hl, hu, _⟩ := dyadic_level hN
  obtain ⟨ht, hqt, htq, hsize, hs⟩ := grid_parameters h hN hq
  have hc : Continuous F := layer_continuous _ _ _ _
  have hn (x) : 0 ≤ F x := layer_nonneg _ _ _ _ x
  have he : F 0 = ((K : ℝ) + 1) ^ h := layer_zero _ _ _ _
  have hp : 0 < F 0 := by rw [he]; positivity
  have hq' := zero_lt_one.trans_le hq
  have hpos : 0 < (∫ x, F x ^ q ∂torusMeasure (Axes h)) :=
    (hc.rpow_const (p := q) (fun _ => Or.inr hq'.le)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (.of_compactSpace _) (fun x => Real.rpow_nonneg (hn x) q)
      (x := 0) (Real.rpow_pos_of_pos hp q).ne'
  refine ⟨F, layer_mem hsize hl, hc, hp, fun x => ⟨hn x, layer_max h K L t x⟩, hpos, ?_⟩
  rw [he]
  exact moment_scale hpos.le hN hu hq htq hs (real_moment ht hsize hq hqt)

end Moments

/-- Lower half of the uniform moment law, with a constant depending only on h. -/
theorem moment_lower {h N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 1 ≤ q) :
    ∃ f ∈ crossSpace (Axes h) N, 0 < ‖f 0‖ ∧ (∀ x, ‖f x‖ ≤ ‖f 0‖) ∧
      0 < (∫ x, ‖f x‖ ^ q ∂torusMeasure (Axes h)) ∧
      (N : ℝ) ^ (1 / q) * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q)) *
        (∫ x, ‖f x‖ ^ q ∂torusMeasure (Axes h)) ^ (1 / q) ≤ Moments.lowerConstant h * ‖f 0‖ := by
  obtain ⟨F, hF, _, h₀, hmax, hp, hbound⟩ := Moments.real_witness (h := h) hN hq
  refine ⟨fun x => (F x : ℂ), hF, ?_⟩
  have hn (x) : ‖(F x : ℂ)‖ = F x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmax x).1]
  simp_rw [hn]
  exact ⟨h₀, fun x => (hmax x).2, hp, hbound⟩

end HyperbolicCross
