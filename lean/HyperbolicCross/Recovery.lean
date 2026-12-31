import HyperbolicCross.RecoveryExtension

/-!
# Exact deterministic minimax error

Finite error guarantees and norming constants correspond one-for-one for
positive noise. The infima are taken in the extended nonnegative reals,
so the statement also covers insufficient sample budgets.
-/

open scoped ENNReal

noncomputable section

namespace HyperbolicCross.Recovery

variable {ι : Type} [Fintype ι] {N m : ℕ} {ε B : ℝ}

/-- The two feasible sets agree after scaling by the noise radius. -/
theorem achievable_iff_design (hε : 0 < ε) (hB : 0 ≤ B) :
    Achieves ι N m ε (ε * B) ↔ Design ι N m B :=
  ⟨fun ha => ha.design hε hB, fun hd => design_achieves hd hB hε.le⟩

/-- Best norming loss with at most m distinct points, possibly infinite. -/
def normingLoss (ι : Type) [Fintype ι] (N m : ℕ) : ℝ≥0∞ :=
  ⨅ b : {B : ℝ // 0 ≤ B ∧ Design ι N m B}, ENNReal.ofReal b.val

/-- Infimal worst-case error over bounded-output adaptive algorithms. -/
def minimaxError (ι : Type) [Fintype ι] (N m : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ e : {E : ℝ // 0 ≤ E ∧ Achieves ι N m ε E}, ENNReal.ofReal e.val

/-- Adaptation cannot improve the deterministic worst-case error. -/
theorem minimax_eq (ι : Type) [Fintype ι] (N m : ℕ) (hε : 0 < ε) :
    minimaxError ι N m ε = ENNReal.ofReal ε * normingLoss ι N m := by
  apply le_antisymm
  · rw [mul_comm, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top]
    unfold normingLoss
    refine le_iInf ?_
    rintro ⟨b, hb, hd⟩
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top,
      mul_comm, ← ENNReal.ofReal_mul hε.le]
    exact iInf_le (fun e : {E : ℝ // 0 ≤ E ∧ Achieves ι N m ε E} => ENNReal.ofReal e.val)
      ⟨ε * b, mul_nonneg hε.le hb, design_achieves hd hb hε.le⟩
  · unfold minimaxError
    refine le_iInf ?_
    rintro ⟨e, he, ha⟩
    have hb := div_nonneg he hε.le
    have h : Achieves ι N m ε (ε * (e / ε)) := by rwa [mul_div_cancel₀ _ hε.ne']
    have hl : normingLoss ι N m ≤ ENNReal.ofReal (e / ε) :=
      iInf_le (fun b : {B : ℝ // 0 ≤ B ∧ Design ι N m B} => ENNReal.ofReal b.val)
        ⟨e / ε, hb, h.design hε hb⟩
    refine (mul_le_mul_right hl (ENNReal.ofReal ε)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne']

/-- Fewer queries than degrees of freedom give infinite minimax error. -/
theorem minimax_eq_top (hε : 0 < ε) (hm : m < (Energy.spectrum ι N).card) :
    minimaxError ι N m ε = ⊤ := by
  have ht : normingLoss ι N m = ⊤ := by
    refine iInf_eq_top.mpr ?_
    rintro ⟨b, _, W, hw, hW⟩
    exact (hm.not_ge (hW.spectrum_card.trans hw)).elim
  rw [minimax_eq ι N m hε, ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne']

end HyperbolicCross.Recovery
