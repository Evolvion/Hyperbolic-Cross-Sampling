import HyperbolicCross.KernelResults

/-!
# The supremum in the uniform moment theorem

The denominators are positive for every nonzero polynomial. This file
passes from the universal upper inequality and explicit lower witness to
the supremum of the ratios used in the paper.
-/

open MeasureTheory Real

noncomputable section
namespace HyperbolicCross.Optimal

abbrev Wave (h : ℕ) := (Axes h → UnitAddCircle) → ℂ

def maximum (h : ℕ) (f : Wave h) := ⨆ x, ‖f x‖

def moment (h : ℕ) (q : ℝ) (f : Wave h) :=
  (∫ x, ‖f x‖^q ∂torusMeasure (Axes h)) ^ (1 / q)

def ratios (h N : ℕ) (q : ℝ) : Set ℝ :=
  {u | ∃ f ∈ crossSpace (Axes h) N, f ≠ 0 ∧ u = maximum h f / moment h q f}

def nikolskii (h N : ℕ) (q : ℝ) := sSup (ratios h N q)

variable {h N : ℕ} {q : ℝ} {f : Wave h}

theorem exists_maximum (hf : Continuous f) :
    ∃ x, maximum h f = ‖f x‖ ∧ ∀ y, ‖f y‖ ≤ maximum h f := by
  obtain ⟨x, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  have ha (y) : ‖f y‖ ≤ ‖f x‖ := hm (Set.mem_univ _)
  have he : maximum h f = ‖f x‖ := by
    refine le_antisymm (ciSup_le ha) ?_
    exact le_ciSup (f := fun y => ‖f y‖) ⟨_,Set.forall_mem_range.mpr ha⟩ x
  exact ⟨x, he, by rw [he]; exact ha⟩

theorem moment_positive (hf : Continuous f) (hn : f ≠ 0) (hq : 1 ≤ q) :
    0 < moment h q f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hq0 := zero_le_one.trans hq
  have hc : Continuous (fun x => ‖f x‖ ^ q) :=
    hf.norm.rpow_const (fun _ => Or.inr hq0)
  apply Real.rpow_pos_of_pos
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
    (fun x => Real.rpow_nonneg (norm_nonneg _) _) (x := x)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne'

/-- The uniform two-sided estimate at the actual supremum over nonzero inputs. -/
theorem moment_law (h : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    let S := (N:ℝ)^(1/q) * (1 + log N / q)^((h:ℝ)*(1-1/q))
    S / Moments.lowerConstant h ≤ nikolskii h N q ∧
    nikolskii h N q ≤ Moments.upperConstant h (Kernel.normConstant (h+1)) * S := by
  intro S
  obtain ⟨hub, g, hg, hgpos, _, hlo⟩ := HyperbolicCross.moment_law (h := h) hN hq
  let U := Moments.upperConstant h (Kernel.normConstant (h+1)) * S
  have hupper : ∀ a ∈ ratios h N q, a ≤ U := by
    rintro a ⟨f,hf,hn,rfl⟩
    have hc := Energy.cross_continuous hf
    obtain ⟨x,hx,_⟩ := exists_maximum hc
    rw [div_le_iff₀ (moment_positive hc hn hq), hx]
    exact hub f hf x
  have hn : g ≠ 0 := by
    intro he
    rw [he] at hgpos
    have hq0 := zero_lt_one.trans_le hq
    simp [Real.zero_rpow hq0.ne', Real.zero_rpow (by positivity : q⁻¹ ≠ 0)] at hgpos
  have mem : maximum h g / moment h q g ∈ ratios h N q := ⟨g,hg,hn,rfl⟩
  refine ⟨le_trans ?_ (le_csSup ⟨U,hupper⟩ mem), csSup_le ⟨_,mem⟩ hupper⟩
  obtain ⟨_,_,hpeak⟩ := exists_maximum (Energy.cross_continuous hg)
  have hp := Moments.lowerConstant_pos h
  rw [div_le_div_iff₀ hp (moment_positive (Energy.cross_continuous hg) hn hq), mul_comm _ (Moments.lowerConstant h)]
  exact hlo.trans (mul_le_mul_of_nonneg_left (hpeak 0) hp.le)

end HyperbolicCross.Optimal
