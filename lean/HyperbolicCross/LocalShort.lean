import HyperbolicCross.MomentUpperDefs
import HyperbolicCross.VolumeUpperDefs
import HyperbolicCross.EnergyFourier
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Short exceptional volumes

On the observed set the integral norm of the reproducer suffices. On the
exceptional set its uniform norm costs a factor of the missing volume.
Evaluating at a point of maximum modulus permits direct absorption, including
the case when the observed bound is zero.
-/

open MeasureTheory
noncomputable section
namespace HyperbolicCross.Kernel

theorem short_split {ι : Type} [Fintype ι] {K f : (ι → UnitAddCircle) → ℂ}
    {E : Set (ι → UnitAddCircle)} {c D : ℝ} (hE : MeasurableSet E)
    (hK : Continuous K) (hf : Continuous f) (hD : ∀ y, ‖K y‖ ≤ D) (hc : 0 ≤ c)
    (hobs : ∀ᵐ y ∂torusMeasure ι, y ∉ E → ‖f y‖ ≤ c)
    (x : ι → UnitAddCircle) (hmax : ∀ y, ‖f y‖ ≤ ‖f x‖)
    (he : (∫ y, K (x-y) * f y ∂torusMeasure ι) = f x) :
    ‖f x‖ ≤ (∫ y, ‖K y‖ ∂torusMeasure ι) * c + (torusMeasure ι).real E * (D * ‖f x‖) := by
  let μ := torusMeasure ι
  have hn : μ.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular μ
  have hk : Continuous (fun y ↦ K (x-y)) := hK.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y ↦ ‖K (x-y)‖ * c) μ :=
    (hk.norm.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hI : Integrable (E.indicator (fun _ ↦ D * ‖f x‖)) μ := (integrable_const _).indicator hE
  calc
    ‖f x‖ = ‖∫ y, K (x-y) * f y ∂μ‖ := congrArg norm he.symm
    _ ≤ (∫ y, ‖K (x-y) * f y‖ ∂μ) := norm_integral_le_integral_norm _
    _ ≤ (∫ y, ‖K (x-y)‖ * c + E.indicator (fun _ ↦ D * ‖f x‖) y ∂μ) := by
      refine integral_mono_ae (((hk.mul hf).norm).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (hi.add hI) ?_
      filter_upwards [hobs] with y hy
      rw [norm_mul]
      by_cases hyE : y ∈ E
      · rw [Set.indicator_of_mem hyE]
        exact (mul_le_mul (hD _) (hmax y) (norm_nonneg _) ((norm_nonneg _).trans (hD y))).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [Set.indicator_of_notMem hyE, add_zero]
        exact mul_le_mul_of_nonneg_left (hy hyE) (norm_nonneg _)
    _ = _ := by
      rw [integral_add hi hI, integral_mul_const, integral_sub_left_eq_self (fun y ↦ ‖K y‖) μ x,
        integral_indicator hE, setIntegral_const, smul_eq_mul]

/-- At every stride meeting the smallness condition, the loss is at most
twice the integral norm of the reproducing kernel. -/
theorem Reproduces.short {h : ℕ} {C : ℝ} (hK : Reproduces (Fin (h+1)) C) (hC : 1 ≤ C) :
    Volume.Short h (2*C) := by
  intro N hN b hb s hs hsmall f hf E hE he c hc hobs y
  let g (x : Fin (h+1) → UnitAddCircle) := (f x : ℂ)
  have hg : Continuous g := Energy.cross_continuous hf
  have ho : ∀ᵐ x ∂torusMeasure (Fin (h+1)), x ∉ E → ‖g x‖ ≤ c := by
    simpa only [g, Complex.norm_real, Real.norm_eq_abs] using hobs
  obtain ⟨x, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.norm.continuousOn
  have hm (u) : ‖g u‖ ≤ ‖g x‖ := hmax (Set.mem_univ _)
  obtain ⟨K, hk, hL, hD, hr⟩ := hK N (by omega) s hs
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at hL hD
  have hsplit := short_split hE hk hg hD hc ho x hm (hr g hf x)
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hmass : (torusMeasure (Fin (h+1))).real E * (C * N * 2^((h+1)*s) * ‖g x‖) ≤
      1/2 * ‖g x‖ := by
    rw [← mul_assoc, mul_comm _ (C * (N:ℝ) * 2^((h+1)*s))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_trans ?_ hsmall)
    gcongr
    linarith
  have hbound := hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hL hc) hmass)
  have hy : |f y| ≤ ‖g x‖ := by simpa only [g, Complex.norm_real, Real.norm_eq_abs] using hm y
  exact hy.trans (by linarith)

end HyperbolicCross.Kernel
