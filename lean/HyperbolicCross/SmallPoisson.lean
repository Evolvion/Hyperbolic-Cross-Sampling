import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Poisson averages with a small exceptional arc set

The Haar and angular averages are normalized to have mass one. At distance
4b from the boundary the Poisson kernel assigns mass at most one half to
every measurable exceptional set of Haar measure b.
-/

open MeasureTheory AddCircle InnerProductSpace Metric

noncomputable section

namespace HyperbolicCross.Small

/-- The unit complex number represented by a point of the additive circle. -/
abbrev point (t : UnitAddCircle) : ℂ := toCircle t

theorem point_norm (t : UnitAddCircle) : ‖point t‖ = 1 := Circle.norm_coe _

theorem point_continuous : Continuous point :=
  continuous_subtype_val.comp continuous_toCircle

theorem point_surj {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, point t = z := by
  let u : Circle := ⟨z, by
    change z ∈ sphere (0 : ℂ) 1
    rwa [Metric.mem_sphere, dist_zero_right]⟩
  obtain ⟨t, ht⟩ := (homeomorphCircle (T := 1) one_ne_zero).surjective u
  rw [homeomorphCircle_apply] at ht
  exact ⟨t, congrArg Subtype.val ht⟩

/-- The normalized circle average in angular variables equals the Haar integral. -/
theorem point_integral (g : ℂ → ℝ) :
    (∫ t, g (point t) ∂haarAddCircle) = Real.circleAverage g 0 1 := by
  have he (x : ℝ) : point (x : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * x) := by
    rw [point, toCircle_apply_mk, Circle.coe_exp, circleMap_zero, div_one, Complex.ofReal_one,
      one_mul]
  rw [integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage 1 0, zero_add, Real.circleAverage_def]
  simp_rw [he]
  simpa only [mul_zero, mul_one] using
    (intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun θ => g (circleMap 0 1 θ)) (by positivity : 2 * Real.pi ≠ 0))

/-- The real Poisson kernel in additive-circle coordinates. -/
def kernel (w : ℂ) (t : UnitAddCircle) : ℝ :=
  (herglotzRieszKernel 0 w (point t)).re

variable {w : ℂ}

theorem kernel_continuous (hw : ‖w‖ < 1) : Continuous (kernel w) := by
  have hn : w ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hw.ne
  exact Complex.continuous_re.comp
    ((continuousOn_herglotzRieszKernel_sphere hn).comp_continuous point_continuous
      (by intro t; rw [Metric.mem_sphere, dist_zero_right, abs_one, point_norm]))

theorem kernel_bounds (hw : ‖w‖ < 1) (t : UnitAddCircle) :
    0 ≤ kernel w t ∧ kernel w t ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  have ht : point t ∈ sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, point_norm]
  have hw' : w ∈ ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  have h₁ := le_re_herglotzRieszKernel ht hw'
  have h₂ := re_herglotzRieszKernel_le ht hw'
  simp only [sub_zero] at h₁ h₂
  simp only [kernel, herglotzRieszKernel, sub_zero]
  exact ⟨(div_nonneg (sub_nonneg.mpr hw.le) (by positivity)).trans h₁, h₂⟩

theorem poisson {g : ℂ → ℝ} (hg : HarmonicOnNhd g (closedBall 0 1))
    (hw : ‖w‖ < 1) :
    (∫ t, kernel w t * g (point t) ∂haarAddCircle) = g w := by
  have hw' : w ∈ ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  rw [← hg.circleAverage_re_herglotzRieszKernel_smul hw', ← point_integral]
  rfl

theorem kernel_integral (hw : ‖w‖ < 1) : (∫ t, kernel w t ∂haarAddCircle) = 1 := by
  simpa only [mul_one] using poisson (g := fun _ => 1) (fun _ _ => harmonicAt_const _) hw

/-- The exceptional set can contribute at most half the gap between the
global and observed bounds. Both bounds may be negative. -/
theorem poisson_upper {Y : Set UnitAddCircle} (hY : MeasurableSet Y)
    {b : ℝ} (hb : 0 < b) (hm : haarAddCircle.real Y = b)
    (hw : ‖w‖ = 1 - 4 * b) {g : UnitAddCircle → ℝ} (hg : Continuous g)
    {M C : ℝ} (hC : C ≤ M) (hmax : ∀ t, g t ≤ M) (hobs : ∀ t ∈ Yᶜ, g t ≤ C) :
    (∫ t, kernel w t * g t ∂haarAddCircle) ≤ (C + M) / 2 := by
  have hw' : ‖w‖ < 1 := by linarith
  let a := (M - C) / (2 * b)
  have he (t : UnitAddCircle) :
      kernel w t * g t ≤ kernel w t * C + Y.indicator (fun _ => a) t := by
    obtain ⟨hl, hu⟩ := kernel_bounds hw' t
    by_cases ht : t ∈ Y
    · rw [Set.indicator_of_mem ht, ← sub_le_iff_le_add', ← mul_sub]
      have hbound : kernel w t ≤ 1 / (2 * b) := by
        rw [hw] at hu
        refine hu.trans ?_
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      refine (mul_le_mul_of_nonneg_left (sub_le_sub (hmax t) le_rfl) hl).trans ?_
      refine (mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hC)).trans_eq ?_
      unfold a
      ring
    · rw [Set.indicator_of_notMem ht, add_zero]
      exact mul_le_mul_of_nonneg_left (hobs t ht) hl
  have hi : Integrable (fun t => kernel w t * g t) haarAddCircle :=
    ((kernel_continuous hw').mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun t => kernel w t * C) haarAddCircle :=
    ((kernel_continuous hw').mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ha : Integrable (Y.indicator (fun _ => a)) haarAddCircle :=
    (integrable_const _).indicator hY
  refine (integral_mono hi (hk.add ha) he).trans_eq ?_
  rw [integral_add' hk ha, integral_mul_const, kernel_integral hw',
    integral_indicator_const _ hY, hm, smul_eq_mul]
  unfold a
  field_simp
  ring

end HyperbolicCross.Small
