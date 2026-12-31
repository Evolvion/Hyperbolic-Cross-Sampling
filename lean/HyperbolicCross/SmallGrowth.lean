import HyperbolicCross.SmallPoisson
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A radial estimate for the logarithm of a polynomial

Each linear factor with its zero inside the disk can be reflected across the
circle without changing its boundary modulus. For the resulting zero-free
factor the Poisson formula applies to the log modulus. A squared-distance
identity bounds the cost of moving from the circle to radius r.
-/

open MeasureTheory AddCircle InnerProductSpace Metric ComplexConjugate Polynomial

noncomputable section

namespace HyperbolicCross.Small

variable {r : ℝ} {a b z : ℂ}

theorem scaled_norm (hr : 0 < r) (hz : ‖z‖ = 1) : ‖(r : ℂ) * z‖ = r := by
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

private theorem radial_identity (r : ℝ) (a x : ℂ) :
    ‖a - (r : ℂ) * x‖ ^ 2 - r * ‖a - x‖ ^ 2 =
      (1 - r) * (‖a‖ ^ 2 - r * ‖x‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_ofReal, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem factor_nonzero (hab : ‖b‖ < ‖a‖) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    a - b * x ≠ 0 := by
  apply sub_ne_zero.mpr
  have hlt : ‖b * x‖ < ‖a‖ :=
    (norm_mul b x).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hab)
  exact fun h => hlt.ne (congrArg (‖·‖) h.symm)

/-- One factor costs at most minus one half of log r. -/
private theorem radial_factor (hr : 0 < r) (hr' : r < 1) (hz : ‖z‖ = 1)
    (hab : ‖b‖ < ‖a‖) :
    Real.log ‖a - b * z‖ + Real.log r / 2 ≤
      ∫ t, kernel ((r : ℂ) * z) t * Real.log ‖a - b * point t‖ ∂haarAddCircle := by
  have hw : ‖(r : ℂ) * z‖ < 1 := (scaled_norm hr hz).trans_lt hr'
  have hg : HarmonicOnNhd (fun x => Real.log ‖a - b * x‖) (closedBall 0 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact AnalyticAt.harmonicAt_log_norm (by fun_prop) (factor_nonzero hab hx)
  rw [poisson hg hw]
  have h₀ : 0 < ‖a - b * z‖ := norm_pos_iff.mpr (factor_nonzero hab hz.le)
  have hsq : r * ‖a - b * z‖ ^ 2 ≤ ‖a - b * ((r : ℂ) * z)‖ ^ 2 := by
    rw [mul_left_comm b (r : ℂ), ← sub_nonneg, radial_identity]
    refine mul_nonneg (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr ?_)
    rw [norm_mul, hz, mul_one]
    exact (mul_le_of_le_one_left (sq_nonneg _) hr'.le).trans
      (pow_le_pow_left₀ (norm_nonneg _) hab.le 2)
  have hl := Real.log_le_log (by positivity) hsq
  rw [Real.log_mul hr.ne' (by positivity), Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  linarith only [hl]

private theorem reflected_modulus (hz : ‖z‖ = 1) (ρ : ℂ) :
    ‖1 - conj ρ * z‖ = ‖z - ρ‖ := by
  have he : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  rw [← Complex.norm_conj (z - ρ), ← one_mul ‖conj (z - ρ)‖, ← hz, ← norm_mul]
  rw [map_sub, mul_sub, he, mul_comm z]

/-- Reflection treats zeros in the open disk while preserving all boundary data. -/
private theorem root_factor (hr : 0 < r) (hr' : r < 1) (t₀ : UnitAddCircle)
    {ρ : ℂ} (hρ : ∀ t, point t ≠ ρ) :
    Real.log ‖point t₀ - ρ‖ + Real.log r / 2 ≤
      ∫ t, kernel ((r : ℂ) * point t₀) t * Real.log ‖point t - ρ‖ ∂haarAddCircle := by
  rcases lt_trichotomy ‖ρ‖ 1 with hi | he | ho
  · have hb : ‖conj ρ‖ < ‖(1 : ℂ)‖ := by rwa [Complex.norm_conj, norm_one]
    have h := radial_factor hr hr' (point_norm t₀) hb
    simpa only [reflected_modulus (point_norm _) ρ] using h
  · obtain ⟨t, ht⟩ := point_surj he
    exact (hρ t ht).elim
  · have hb : ‖(1 : ℂ)‖ < ‖ρ‖ := by rwa [norm_one]
    have h := radial_factor hr hr' (point_norm t₀) hb
    simpa only [one_mul, norm_sub_rev ρ] using h

theorem poly_log_continuous {p : ℂ[X]} (hp : ∀ t, p.eval (point t) ≠ 0) :
    Continuous (fun t => Real.log ‖p.eval (point t)‖) :=
  (p.continuous.comp point_continuous).norm.log (fun t => norm_ne_zero_iff.mpr (hp t))

/-- The weighted average of the boundary logarithm controls its value at a
specified boundary point, with a radial cost linear in the degree. -/
theorem polynomial_growth (hr : 0 < r) (hr' : r < 1) (t₀ : UnitAddCircle)
    {p : ℂ[X]} (hp : ∀ t, p.eval (point t) ≠ 0) :
    Real.log ‖p.eval (point t₀)‖ + p.natDegree * (Real.log r / 2) ≤
      ∫ t, kernel ((r : ℂ) * point t₀) t * Real.log ‖p.eval (point t)‖ ∂haarAddCircle := by
  let w := (r : ℂ) * point t₀
  have hw : ‖w‖ < 1 := (scaled_norm hr (point_norm _)).trans_lt hr'
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with hz | hn'
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (hn.trans hz)
      simp only [hz, Nat.cast_zero, zero_mul, add_zero, eval_C,
        integral_mul_const]
      rw [kernel_integral hw, one_mul]
    have hdeg : 0 < p.natDegree := hn.symm ▸ hn'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp hdeg).ne'
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hρ
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff, sub_ne_zero] at hp
    have hroot (t) := (hp t).1
    have hq (t) := (hp t).2
    have hq' : q ≠ 0 := by
      intro hq0
      exact hq t₀ (by rw [hq0, eval_zero])
    rw [natDegree_mul (X_sub_C_ne_zero _) hq', natDegree_X_sub_C] at hn
    have h₁ := root_factor hr hr' t₀ hroot
    have h₂ := ih q.natDegree (by omega) hq rfl
    have hi₁ : Integrable (fun t => kernel w t * Real.log ‖point t - ρ‖) haarAddCircle :=
      ((kernel_continuous hw).mul ((point_continuous.sub continuous_const).norm.log
        (fun t => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hroot t))))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hi₂ : Integrable (fun t => kernel w t * Real.log ‖q.eval (point t)‖) haarAddCircle :=
      ((kernel_continuous hw).mul (poly_log_continuous hq)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have he (t : UnitAddCircle) :
        Real.log ‖((X - C ρ) * q).eval (point t)‖ =
          Real.log ‖point t - ρ‖ + Real.log ‖q.eval (point t)‖ := by
      rw [eval_mul, eval_sub, eval_X, eval_C, norm_mul]
      exact Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hroot t)))
        (norm_ne_zero_iff.mpr (hq t))
    simp_rw [he, mul_add]
    rw [integral_add hi₁ hi₂, ← hn, Nat.cast_add, Nat.cast_one]
    exact (show _ = _ by ring).trans_le (add_le_add h₁ h₂)

end HyperbolicCross.Small
