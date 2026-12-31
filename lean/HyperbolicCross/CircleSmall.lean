import HyperbolicCross.SmallGrowth
import HyperbolicCross.CirclePolynomial
import HyperbolicCross.EnergyDefs

/-!
# An unconditional small-set Remez inequality on the circle

To avoid boundary zeros we apply the polynomial estimate to the strictly
positive trigonometric polynomial ‖v‖²+ε after clearing negative powers.
Its algebraic degree is at most 4m. Removing ε and taking square roots gives
the absolute exponential rate 16.
-/

open MeasureTheory AddCircle Polynomial ComplexConjugate

noncomputable section

namespace HyperbolicCross
namespace Small

private theorem log_radius {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 8) :
    -Real.log (1 - 4 * b) ≤ 8 * b := by
  have hr : 0 < 1 - 4 * b := by linarith
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hr]
  nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb')]

/-- An algebraic polynomial with no boundary zeros admits the exponential
estimate with rate eight times its degree. -/
theorem polynomial_estimate {p : ℂ[X]} (hp : ∀ t, p.eval (point t) ≠ 0)
    {Y : Set UnitAddCircle} (hY : MeasurableSet Y) (hm : haarAddCircle.real Y ≤ 1 / 8)
    {A : ℝ} (hA : 0 < A) (hobs : ∀ t ∈ Yᶜ, ‖p.eval (point t)‖ ≤ A)
    (t : UnitAddCircle) :
    ‖p.eval (point t)‖ ≤ Real.exp (8 * p.natDegree * haarAddCircle.real Y) * A := by
  let b := haarAddCircle.real Y
  have hb₀ : 0 ≤ b := measureReal_nonneg
  have hpos (x) : 0 < ‖p.eval (point x)‖ := norm_pos_iff.mpr (hp x)
  rcases hb₀.eq_or_lt with hz | hb
  · have hcont : Continuous (fun x => ‖p.eval (point x)‖) := (p.continuous.comp point_continuous).norm
    let V := {x | A < ‖p.eval (point x)‖}
    have hV : IsOpen V := isOpen_lt continuous_const hcont
    have hsub : V ⊆ Y := by
      intro x hx
      by_contra hx'
      exact (not_lt.mpr (hobs x hx')) hx
    have hle : ‖p.eval (point t)‖ ≤ A := by
      by_contra! h
      have hmass := hV.measure_pos haarAddCircle ⟨t, h⟩
      have ht : 0 < b := ENNReal.toReal_pos (hmass.trans_le (measure_mono hsub)).ne'
        (measure_ne_top _ _)
      exact ht.ne hz
    change ‖p.eval (point t)‖ ≤ Real.exp (8 * p.natDegree * b) * A
    rwa [← hz, mul_zero, Real.exp_zero, one_mul]
  let g (x) := Real.log ‖p.eval (point x)‖
  have hg : Continuous g := poly_log_continuous hp
  obtain ⟨x, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  have htop (u) : g u ≤ g x := hmax (Set.mem_univ u)
  have hout (u) (hu : u ∈ Yᶜ) : g u ≤ Real.log A := Real.log_le_log (hpos u) (hobs u hu)
  have hlog : g t ≤ 8 * p.natDegree * b + Real.log A := by
    refine (htop t).trans ?_
    rcases le_total (g x) (Real.log A) with hc | hc
    · exact hc.trans (le_add_of_nonneg_left (by positivity))
    let r := 1 - 4 * b
    have hr : 0 < r := by unfold r b; linarith
    have hr' : r < 1 := by unfold r; linarith
    have hw : ‖(r : ℂ) * point x‖ = 1 - 4 * b := scaled_norm hr (point_norm x)
    have hmean : g x + p.natDegree * (Real.log r / 2) ≤ (Real.log A + g x) / 2 :=
      (polynomial_growth hr hr' x hp).trans (poisson_upper hY hb rfl hw hg hc htop hout)
    have hl : -Real.log r ≤ 8 * b := log_radius hb hm
    linarith only [hmean, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) p.natDegree)]
  have he := Real.exp_le_exp.mpr hlog
  unfold g at he
  rwa [Real.exp_log (hpos t), Real.exp_add, Real.exp_log hA] at he

/-- The Fourier interval is symmetric under conjugation. -/
private theorem conjugate_mem {m : ℕ} {v : UnitAddCircle → ℂ} (hv : v ∈ circleSpace m) :
    (fun t => conj (v t)) ∈ circleSpace m := by
  unfold circleSpace at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, hk, rfl⟩ := hv
    apply Submodule.subset_span
    exact ⟨-k, by simpa only [Int.natAbs_neg] using hk, funext fun _ => fourier_neg.symm⟩
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ hv hw
  | smul a v _ hv =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (conj a) hv

/-- Multiplication by a unit-modulus power clears the negative frequencies
of the regularized square without changing its modulus. -/
private theorem regularized_square {m : ℕ} {v : UnitAddCircle → ℂ} (hv : v ∈ circleSpace m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], p.natDegree ≤ 4 * m ∧ ∀ t, ‖p.eval (point t)‖ = ‖v t‖ ^ 2 + ε := by
  obtain ⟨p, hp, he⟩ := circle_polynomial hv
  obtain ⟨q, hq, hf⟩ := circle_polynomial (conjugate_mem hv)
  refine ⟨p * q + C (ε : ℂ) * X ^ (2 * m), ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
      ((natDegree_C_mul_le _ _).trans ?_))
    · omega
    · rw [natDegree_X_pow]
      omega
  intro t
  have hpow : (point t) ^ (2 * m) = (point t) ^ m * (point t) ^ m := by
    rw [two_mul, pow_add]
  have hid : (p * q + C (ε : ℂ) * X ^ (2 * m)).eval (point t) =
      (point t) ^ (2 * m) * (((‖v t‖ ^ 2 + ε : ℝ) : ℂ)) := by
    rw [eval_add, eval_mul, eval_mul, eval_C, eval_X_pow, hpow, he t, hf t,
      Complex.ofReal_add, Complex.sq_norm, ← Complex.mul_conj]
    unfold point
    ring
  rw [hid, norm_mul, norm_pow, point_norm, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The factor 4m in the algebraic degree gives rate 32 for squared norms. -/
private theorem regularized_bound {m : ℕ} {v : UnitAddCircle → ℂ} (hv : v ∈ circleSpace m)
    {Y : Set UnitAddCircle} (hY : MeasurableSet Y) (hm : haarAddCircle.real Y ≤ 1 / 8)
    {c : ℝ} (hobs : ∀ t ∈ Yᶜ, ‖v t‖ ≤ c) {ε : ℝ} (hε : 0 < ε) (t : UnitAddCircle) :
    ‖v t‖ ^ 2 + ε ≤ Real.exp (32 * ((m : ℝ) * haarAddCircle.real Y)) * (c ^ 2 + ε) := by
  obtain ⟨p, hp, he⟩ := regularized_square hv hε
  have hn (u) : p.eval (point u) ≠ 0 :=
    norm_pos_iff.mp (by rw [he]; positivity)
  have hc (u) (hu : u ∈ Yᶜ) : ‖p.eval (point u)‖ ≤ c ^ 2 + ε := by
    rw [he]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hobs u hu) 2) _
  rw [← he]
  refine (polynomial_estimate hn hY hm (by positivity) hc t).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  have hdeg : (p.natDegree : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hp
  have hmass : 0 ≤ haarAddCircle.real Y := measureReal_nonneg
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg (by norm_num : (0 : ℝ) ≤ 8))
    hmass).trans_eq (by ring)

end Small

/-- The small exceptional set input holds with the absolute constant 16. -/
theorem circle_small_sixteen : Energy.CircleInput 16 := by
  intro m _hm v hv Y hY hm c hc hobs t
  let L := (m : ℝ) * haarAddCircle.real Y
  have he : ‖v t‖ ^ 2 ≤ Real.exp (32 * L) * c ^ 2 := by
    apply le_of_forall_pos_le_add
    intro η hη
    let ε := η / Real.exp (32 * L)
    have hε : 0 < ε := by unfold ε; positivity
    have h := Small.regularized_bound hv hY hm hobs hε t
    refine (le_add_of_nonneg_right hε.le).trans (h.trans_eq ?_)
    change Real.exp (32 * L) * (c ^ 2 + ε) = _
    rw [mul_add, show Real.exp (32 * L) * ε = η from
      mul_div_cancel₀ η (Real.exp_pos _).ne']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  exact he.trans_eq (by unfold L; ring_nf)

theorem circle_small : ∃ C : ℝ, 0 < C ∧ Energy.CircleInput C :=
  ⟨16, by norm_num, circle_small_sixteen⟩

end HyperbolicCross
