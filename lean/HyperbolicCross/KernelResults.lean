import HyperbolicCross.KernelAction
import HyperbolicCross.MomentUpper
import HyperbolicCross.VolumeUpperDefs

/-!
# Consequences of the kernel construction

The moment estimate has no kernel hypothesis. For the two fine operators
we collect the bounds needed in the small-volume argument.
-/

open MeasureTheory Finset Real

noncomputable section
namespace HyperbolicCross

/-- Both estimates have constants independent of the moment and the bandwidth. -/
theorem moment_law {h N : ℕ} {q : ℝ} (hN : 1 ≤ N) (hq : 1 ≤ q) :
    let S := (N : ℝ) ^ (1 / q) * (1 + log N / q) ^ ((h : ℝ) * (1 - 1 / q))
    let M (f : (Axes h → UnitAddCircle) → ℂ) :=
      (∫ y, ‖f y‖ ^ q ∂torusMeasure (Axes h)) ^ (1 / q)
    (∀ f ∈ crossSpace (Axes h) N, ∀ x,
      ‖f x‖ ≤ Moments.upperConstant h (Kernel.normConstant (h+1)) * S * M f) ∧
    ∃ f ∈ crossSpace (Axes h) N, 0 < M f ∧ (∀ x, ‖f x‖ ≤ ‖f 0‖) ∧
      S * M f ≤ Moments.lowerConstant h * ‖f 0‖ := by
  have hh : Kernel.Reproduces (Axes h) (Kernel.normConstant (h+1)) := by
    simpa only [Axes, Fintype.card_option, Fintype.card_fin] using Kernel.reproduces (Axes h)
  exact moment_bounds hh (Kernel.one_le_normConstant _) hN hq

namespace Kernel

abbrev Domain (h : ℕ) := Fin (h+1) → UnitAddCircle
abbrev μ (h : ℕ) := torusMeasure (Fin (h+1))
abbrev region (h N : ℕ) := simplex (Fin (h+1)) (depth (h+1) N 4)
abbrev fine (h N : ℕ) (w : Bool) := act w 4 (region h N)
abbrev massOn {h : ℕ} (F : Set (Domain h)) (f : Domain h → ℂ) :=
  √(∫ x in F, ‖f x‖^2 ∂μ h)

variable {h N : ℕ} {F : Set (Domain h)} {f : Domain h → ℂ}

theorem fine_continuous (w : Bool) (N : ℕ) (hf : Integrable f (μ h)) :
    Continuous (fine h N w f) :=
  act_continuous w 4 (subset_refl _) hf

theorem fine_reproduce (w : Bool) (hf : f ∈ crossSpace (Fin (h+1)) N) : fine h N w f = f := by
  simpa only [Fintype.card_fin] using reproduce w (s := 4) (by decide) hf

theorem fine_split (w : Bool) (hf : f ∈ crossSpace (Fin (h+1)) N) (hF : MeasurableSet F) :
    f - fine h N w (F.indicator f) = fine h N w (Fᶜ.indicator f) := by
  have hi := (Energy.cross_continuous hf).integrable_of_hasCompactSupport
    (μ := μ h) (.of_compactSpace _)
  rw [sub_eq_iff_eq_add]
  funext x
  conv_lhs => rw [← fine_reproduce w hf]
  simp only [Pi.add_apply, fine, act]
  rw [← integral_add (poly_integrable _ _ _ (hi.indicator hF.compl) _)
      (poly_integrable _ _ _ (hi.indicator hF) _)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ F <;> simp [hy]

theorem fine_observed (w : Bool) (N : ℕ) (hf : Integrable f (μ h)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ x ∂μ h, ‖f x‖ ≤ c) (x : Domain h) :
    ‖fine h N w f x‖ ≤ normConstant (h+1) * (Volume.height N)^h * c := by
  refine (act_le w 4 (region h N) hf hb x).trans (mul_le_mul_of_nonneg_right ?_ hc)
  have hl := integral_depth (ι := Fin (h+1)) w N 4
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_ofNat] at hl
  have hu : 1 + (Nat.log 2 N : ℝ) / 4 ≤ Volume.height N := by
    unfold Volume.height
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _)
    (zero_le_one.trans (one_le_normConstant _)))


theorem massOn_le_const {b A : ℝ} (hb : (μ h).real F ≤ b) (hA : 0 ≤ A)
    (hu : ∀ x, ‖f x‖ ≤ A) : massOn F f ≤ √b * A := by
  have hb0 := measureReal_nonneg.trans hb
  have ht : (∫ x in F, ‖f x‖^2 ∂μ h) ≤ b * A^2 := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (integrable_const (A^2)) (Filter.Eventually.of_forall fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (hu x) _)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  exact (sqrt_le_sqrt ht).trans_eq (by rw [sqrt_mul hb0, sqrt_sq hA])


theorem fine_pointwise (N : ℕ) {b K : ℝ} (hK : normConstant (h+1) * 2^((h+1)*4) ≤ K)
    (hN : 1 ≤ N) (hf : Continuous f) (hF : MeasurableSet F) (hb : (μ h).real F ≤ b)
    (x : Domain h) :
    ‖fine h N true (F.indicator f) x‖ ≤ K * N * √b * massOn F f := by
  let G (y : Domain h) := poly true 4 (region h N) (x-y)
  have hc : Continuous G := (poly_continuous _ _ _).comp (continuous_const.sub continuous_id)
  have hn := zero_le_one.trans (one_le_normConstant (h+1))
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ normConstant (h+1) * (2:ℝ)^((h+1)*4)).trans hK
  have hg (y : Domain h) : ‖G y‖ ≤ K*N := by
    have hl := bound_depth hN (s := 4) (by decide) (x-y)
    rw [Fintype.card_fin, mul_right_comm] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg N))
  rw [fine, act_indicator _ _ _ _ hF]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  have hu := integral_mul_norm_le_Lp_mul_Lq (μ := (μ h).restrict F)
    Real.HolderConjugate.two_two (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hu
  rw [mul_comm (K * N)]
  exact hu.trans (mul_le_mul_of_nonneg_right (massOn_le_const hb (by positivity) hg)
    (sqrt_nonneg _))

end Kernel
end HyperbolicCross

