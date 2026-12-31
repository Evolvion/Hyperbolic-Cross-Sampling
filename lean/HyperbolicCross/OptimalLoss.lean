import HyperbolicCross.Recovery
import HyperbolicCross.VolumeUpperBasic

/-!
# The two optimal constants

The exceptional-set loss is a real minimum. The sampling loss is an
extended nonnegative infimum, since there may be no injective design.
No attainment of this latter infimum is used.
-/

open MeasureTheory HyperbolicCross.Recovery
open scoped ENNReal

noncomputable section

namespace HyperbolicCross

/-- Least exceptional-set loss on its natural domain, 1 ≤ N and 0 ≤ b < 1. -/
def missingLoss (ι : Type) [Fintype ι] (N : ℕ) (b : ℝ) : ℝ :=
  sInf {B : ℝ | Controls ι N b B}

namespace Optimal

variable {ι : Type} [Fintype ι] {N m : ℕ} {b B : ℝ}

private theorem controls_nonempty (ι : Type) [Fintype ι] (N : ℕ) (hb : b < 1) :
    {B : ℝ | Controls ι N b B}.Nonempty := by
  have hh := (circle_remez N).controls_linear ι (sub_pos.mpr hb)
  rw [sub_sub_cancel] at hh
  exact ⟨_, hh⟩

/-- The infimum over admissible loss factors is admissible. -/
theorem missing_controls (ι : Type) [Fintype ι] (N : ℕ) (hb' : b < 1) :
    Controls ι N b (missingLoss ι N b) := by
  have hs := controls_nonempty ι N hb'
  intro f hf E hE he c hc hobs x
  rcases hc.eq_or_lt with hz | hp
  · obtain ⟨D, hD⟩ := hs
    simpa only [← hz, mul_zero] using hD f hf E hE he c hc hobs x
  rw [← div_le_iff₀ hp]
  exact le_csInf hs (fun D hD => (div_le_iff₀ hp).mpr (hD f hf E hE he c hc hobs x))

theorem missing_le (hn : 1 ≤ N) (hb : 0 ≤ b) (hc : Controls ι N b B) :
    missingLoss ι N b ≤ B :=
  csInf_le ⟨1, fun _ h => Controls.one_le h hn hb⟩ hc

/-- Least constant over the real-valued class. -/
theorem missing_least (ι : Type) [Fintype ι] (hn : 1 ≤ N) (hb : 0 ≤ b) (hb' : b < 1) :
    IsLeast {B : ℝ | Controls ι N b B} (missingLoss ι N b) :=
  ⟨missing_controls ι N hb', fun _ h => missing_le hn hb h⟩

/-- The complex class has exactly the same least constant. -/
theorem missing_least_complex (ι : Type) [Fintype ι] (hn : 1 ≤ N) (hb : 0 ≤ b) (hb' : b < 1) :
    IsLeast {B : ℝ | CControls ι N b B} (missingLoss ι N b) :=
  ⟨controls_iff_complex.mp (missing_controls ι N hb'),
    fun _ h => missing_le hn hb (controls_iff_complex.mpr h)⟩

theorem missing_le_iff (hn : 1 ≤ N) (hb : 0 ≤ b) (hb' : b < 1) :
    missingLoss ι N b ≤ B ↔ Controls ι N b B :=
  ⟨(missing_controls ι N hb').raise, missing_le hn hb⟩

/-- At the zero-volume endpoint, continuity removes any exceptional null set. -/
theorem missing_zero (ι : Type) [Fintype ι] (hn : 1 ≤ N) :
    missingLoss ι N 0 = 1 := by
  apply le_antisymm _ ((missing_controls ι N zero_lt_one).one_le hn le_rfl)
  apply missing_le hn le_rfl
  apply controls_iff_complex.mpr
  intro f hf E _ he c _ hobs x
  have hz : torusMeasure ι E = 0 :=
    (measureReal_eq_zero_iff).mp (he.antisymm measureReal_nonneg)
  have ho : ∀ᵐ y ∂torusMeasure ι, y ∉ E := ae_iff.mpr (by simpa using hz)
  have hd : Dense {y | ‖f y‖ ≤ c} :=
    Measure.dense_of_ae ((hobs.and ho).mono (fun _ h => h.1 h.2))
  have hs : IsClosed {y | ‖f y‖ ≤ c} :=
    isClosed_le (Energy.cross_continuous hf).norm continuous_const
  rw [one_mul]
  have hx := hd x
  rwa [hs.closure_eq] at hx

/-- A design gives an upper bound on the sampling infimum. -/
theorem norming_le (hn : 1 ≤ N) (hD : Design ι N m B) :
    normingLoss ι N m ≤ ENNReal.ofReal B := by
  have hb : 0 ≤ B := by
    obtain ⟨_, _, hW⟩ := hD
    exact zero_le_one.trans (hW.real.one_le hn)
  exact iInf_le (fun a : {A : ℝ // 0 ≤ A ∧ Design ι N m A} => ENNReal.ofReal a.val)
    ⟨B, hb, hD⟩

/-- A bound for every design passes unchanged to the infimum, including ∞. -/
theorem le_norming (hl : ∀ D : ℝ, Design ι N m D → B ≤ D) :
    ENNReal.ofReal B ≤ normingLoss ι N m := by
  unfold normingLoss
  refine le_iInf ?_
  rintro ⟨D, _, hd⟩
  exact ENNReal.ofReal_le_ofReal (hl D hd)

/-- A finite strict upper bound on the infimum is itself feasible. -/
theorem design_above (h : normingLoss ι N m < ENNReal.ofReal B) : Design ι N m B := by
  obtain ⟨⟨D, hd, W, hw, hW⟩, hlt⟩ := iInf_lt_iff.mp h
  have hh : D < B := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).mp hlt
  exact ⟨W, hw, hW.restrict le_rfl hh.le⟩

/-- Empty infima have value ∞. -/
theorem norming_eq_top_iff (hn : 1 ≤ N) :
    normingLoss ι N m = ⊤ ↔ ¬ ∃ B : ℝ, Design ι N m B := by
  constructor
  · rintro ht ⟨B, hD⟩
    have h := norming_le hn hD
    rw [ht] at h
    exact ENNReal.ofReal_ne_top (top_unique h)
  · intro h
    refine iInf_eq_top.mpr ?_
    rintro ⟨B, _, hD⟩
    exact (h ⟨B, hD⟩).elim

/-- The same infimum results from real polynomials and nonempty point sets. -/
theorem norming_eq_real (ι : Type) [Fintype ι] (m : ℕ) (hn : 1 ≤ N) :
    normingLoss ι N m =
      ⨅ b : {B : ℝ // ∃ W : Finset (ι → UnitAddCircle), W.Nonempty ∧ W.card ≤ m ∧
        Norms N W B}, ENNReal.ofReal b.val := by
  apply le_antisymm
  · refine le_iInf ?_
    rintro ⟨D, W, _, hw, hW⟩
    exact norming_le hn ⟨W, hw, hW.complex⟩
  · unfold normingLoss
    refine le_iInf ?_
    rintro ⟨D, _, W, hw, hW⟩
    exact iInf_le (fun b : {B : ℝ // ∃ W : Finset (ι → UnitAddCircle),
      W.Nonempty ∧ W.card ≤ m ∧ Norms N W B} => ENNReal.ofReal b.val)
      ⟨D, W, hW.real.nonempty hn, hw, hW.real⟩

/-- The nonempty-set convention also holds literally in the complex class. -/
theorem norming_eq_complex (ι : Type) [Fintype ι] (m : ℕ) (hn : 1 ≤ N) :
    normingLoss ι N m =
      ⨅ b : {B : ℝ // ∃ W : Finset (ι → UnitAddCircle), W.Nonempty ∧ W.card ≤ m ∧
        CNorms N W B}, ENNReal.ofReal b.val := by
  have he : Norms (ι := ι) N = CNorms N :=
    funext fun _ => funext fun _ => propext norms_iff_complex
  rw [← he]
  exact norming_eq_real ι m hn

/-- Strict avoidance transfers the loss without any factor, before or
after optimizing over all sampling sets. -/
theorem transfer (ι : Type) [Fintype ι] (hn : 1 ≤ N) (hb : 0 ≤ b)
    (hbudget : b * (m : ℝ) < 1) :
    ENNReal.ofReal (missingLoss ι N b) ≤ normingLoss ι N m := by
  apply le_norming
  rintro D ⟨W, hw, hW⟩
  exact missing_le hn hb (hW.real.controls
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hb).trans_lt hbudget))

end Optimal
end HyperbolicCross
