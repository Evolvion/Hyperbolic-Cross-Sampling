import HyperbolicCross.MomentUpperConvolution
import HyperbolicCross.MomentUpperScale
import HyperbolicCross.MomentLower
import HyperbolicCross.EnergyFourier

/-!
# Uniform upper and lower bounds for the Nikol'skii ratio

At scale ⌈q⌉ a reproducing kernel gives the upper estimate for each point.
On the distinguished-axis torus the lower construction attains the matching
scale at the origin. Both constants are independent of bandwidth and order.
-/

open MeasureTheory

noncomputable section

namespace HyperbolicCross

variable {ι : Type} [Fintype ι] {h N : ℕ} {q C : ℝ}

/-- The interpolation argument works for an arbitrary finite coordinate type. -/
theorem Kernel.Reproduces.moment_upper (hK : Kernel.Reproduces ι C) (hC : 1 ≤ C)
    (hN : 1 ≤ N) (hq : 1 ≤ q) {f : (ι → UnitAddCircle) → ℂ}
    (hf : f ∈ crossSpace ι N) (x : ι → UnitAddCircle) :
    ‖f x‖ ≤ Moments.upperConstant (Fintype.card ι - 1) C *
      ((N : ℝ) ^ (1 / q) *
        (1 + Real.log N / q) ^ (((Fintype.card ι - 1 : ℕ) : ℝ) * (1 - 1 / q))) *
      (∫ y, ‖f y‖ ^ q ∂torusMeasure ι) ^ (1 / q) := by
  let s := ⌈q⌉₊
  have hqs : q ≤ (s : ℝ) := Nat.le_ceil q
  have hs : 1 ≤ s := by exact_mod_cast hq.trans hqs
  have hs' : (s : ℝ) ≤ 2 * q := by
    have hu : (s : ℝ) < q + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hq)
    linarith
  obtain ⟨K, hc, hl, hu, he⟩ := hK N hN s hs
  have hh := Kernel.convolution_bound hc hl hu (Energy.cross_continuous hf) hq x (he f hf x)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Moments.kernel_scale hC hN hq (by omega) hqs hs')
    (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _))

/-- The upper half of the uniform moment law, in the coordinates of moment_lower. -/
theorem moment_upper (hK : Kernel.Reproduces (Axes h) C) (hC : 1 ≤ C)
    (hN : 1 ≤ N) (hq : 1 ≤ q) {f : (Axes h → UnitAddCircle) → ℂ}
    (hf : f ∈ crossSpace (Axes h) N) (x : Axes h → UnitAddCircle) :
    ‖f x‖ ≤ Moments.upperConstant h C *
      ((N : ℝ) ^ (1 / q) * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q))) *
      (∫ y, ‖f y‖ ^ q ∂torusMeasure (Axes h)) ^ (1 / q) := by
  simpa only [Axes, Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel] using
    hK.moment_upper hC hN hq hf x

/-- Two-sided bounds at the identical scale. The positive lower witness
avoids any convention for division by a vanishing q-norm. -/
theorem moment_bounds (hK : Kernel.Reproduces (Axes h) C) (hC : 1 ≤ C)
    (hN : 1 ≤ N) (hq : 1 ≤ q) :
    let S := (N : ℝ) ^ (1 / q) * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q))
    let M (f : (Axes h → UnitAddCircle) → ℂ) :=
      (∫ y, ‖f y‖ ^ q ∂torusMeasure (Axes h)) ^ (1 / q)
    (∀ f ∈ crossSpace (Axes h) N, ∀ x, ‖f x‖ ≤ Moments.upperConstant h C * S * M f) ∧
    ∃ f ∈ crossSpace (Axes h) N, 0 < M f ∧ (∀ x, ‖f x‖ ≤ ‖f 0‖) ∧
      S * M f ≤ Moments.lowerConstant h * ‖f 0‖ := by
  intro S M
  refine ⟨fun _ hf x => moment_upper hK hC hN hq hf x, ?_⟩
  obtain ⟨f, hf, _, hmax, hi, hb⟩ := moment_lower (h := h) hN hq
  exact ⟨f, hf, Real.rpow_pos_of_pos hi _, hmax, hb⟩

end HyperbolicCross
