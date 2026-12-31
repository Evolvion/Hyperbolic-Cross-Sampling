import HyperbolicCross.RecoveryTree
import HyperbolicCross.DimensionSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Recovery by pointwise Hahn–Banach extension

The norming bound makes evaluation a bounded linear functional of the exact
sample vector. Extend each such functional to all complex data vectors.
The norms of these extensions have the same uniform bound.
-/

noncomputable section

namespace HyperbolicCross.Recovery

open Energy

variable {ι : Type} [Fintype ι] {N m : ℕ} {W : Finset (ι → UnitAddCircle)} {ε B : ℝ}

/-- Extension of evaluation from the subspace of noiseless samples. -/
theorem recovery_functional (hW : CNorms N W B) (hB : 0 ≤ B) (x : ι → UnitAddCircle) :
    ∃ g : (W → ℂ) →L[ℂ] ℂ, ‖g‖ ≤ B ∧ ∀ f : crossSpace ι N, g (sampleMap N W f) = f.val x := by
  let T := sampleMap N W
  let e := LinearEquiv.ofInjective T hW.injective
  let p : T.range →ₗ[ℂ] ℂ :=
    { toFun := fun y => (e.symm y).val x
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro c a; rw [map_smul]; rfl }
  have hb (y : T.range) : ‖p y‖ ≤ B * ‖y‖ := by
    apply hW _ (e.symm y).property ‖y‖ (norm_nonneg _) _ x
    intro w hw
    change ‖T (e.symm y) ⟨w, hw⟩‖ ≤ ‖y.val‖
    have hy : T (e.symm y) = y.val := LinearEquiv.ofInjective_symm_apply T y
    rw [hy]
    exact norm_le_pi_norm _ _
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq T.range (p.mkContinuous B hb)
  refine ⟨g, hn.trans_le (p.mkContinuous_norm_le hB hb), ?_⟩
  intro f
  have he : g (T f) = (e.symm (e f)).val x := hg (e f)
  rwa [e.symm_apply_apply] at he

/-- An arbitrary norming set provides an algorithm using fixed locations. -/
theorem design_achieves (hD : Design ι N m B) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    Achieves ι N m ε (ε * B) := by
  obtain ⟨W, hw, hW⟩ := hD
  choose g hg he using recovery_functional hW hB
  let e : W ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  let loc (i : Fin W.card) := (e.symm i).val
  let data (d : Fin W.card → ℂ) (w : W) := d (e w)
  let R (d : Fin W.card → ℂ) : Output (ι → UnitAddCircle) :=
    ⟨fun x => g x (data d), B * ‖data d‖, fun x =>
      ((g x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _))⟩
  refine ⟨W.card, hw, fixed W.card loc R, ?_⟩
  intro f hf out ho x
  obtain ⟨d, rfl, hd⟩ := fixed_output ho
  let v : crossSpace ι N := ⟨f, hf⟩
  have h : ‖data d - sampleMap N W v‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro w
    change ‖d (e w) - f w.val‖ ≤ ε
    simpa only [loc, e.symm_apply_apply] using hd (e w)
  change ‖g x (data d) - v.val x‖ ≤ ε * B
  rw [← he x v, ← map_sub, mul_comm ε]
  exact ((g x).le_opNorm _).trans (mul_le_mul (hg x) h (norm_nonneg _) hB)

end HyperbolicCross.Recovery
