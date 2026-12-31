import HyperbolicCross.Transfer

/-!
# Changing the coordinates of a sampling set

The recursive construction fixes one coordinate at each step. An equivalence
of axis sets changes neither the frequency budget nor the loss.
-/

noncomputable section
namespace HyperbolicCross

open AddCircle UnitAddTorus Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N m : ℕ} {B : ℝ}

/-- The complex formulation permits complex partial reconstructions. -/
def CNorms (N : ℕ) (W : Finset (ι → UnitAddCircle)) (B : ℝ) : Prop :=
  ∀ f ∈ crossSpace ι N, ∀ c : ℝ, 0 ≤ c → (∀ w ∈ W, ‖f w‖ ≤ c) → ∀ x, ‖f x‖ ≤ B*c

/-- A design uses at most the prescribed number of distinct sampling points. -/
def Design (ι : Type) [Fintype ι] (N m : ℕ) (B : ℝ) : Prop :=
  ∃ W : Finset (ι → UnitAddCircle), W.card ≤ m ∧ CNorms N W B

theorem cross_mono (ι : Type) [Fintype ι] (hle : N ≤ m) : crossSpace ι N ≤ crossSpace ι m := by
  apply Submodule.span_mono
  rintro f ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans hle, rfl⟩

theorem CNorms.real {W : Finset (ι → UnitAddCircle)} (hW : CNorms N W B) :
    Norms N W B := by
  intro f hf c hc hw x
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    hW _ hf c hc (fun w h => by simpa using hw w h) x

theorem CNorms.restrict {W : Finset (ι → UnitAddCircle)} {M : ℕ} {A : ℝ}
    (hW : CNorms N W B) (hM : M ≤ N) (hA : B ≤ A) : CNorms M W A := by
  intro f hf c hc hw x
  exact (hW _ (cross_mono ι hM hf) c hc hw x).trans (mul_le_mul_of_nonneg_right hA hc)

theorem cross_reindex (e : ι ≃ κ) {f : (κ → UnitAddCircle) → ℂ}
    (hf : f ∈ crossSpace κ N) : (fun x => f (x ∘ e.symm)) ∈ crossSpace ι N := by
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨k, hk, rfl⟩
    apply Submodule.subset_span
    refine ⟨k ∘ e, ?_, ?_⟩
    · exact (e.prod_comp (fun j => max 1 (k j).natAbs)).trans_le hk
    · funext x
      simp only [mFourier, ContinuousMap.coe_mk]
      apply Fintype.prod_equiv e.symm
      intro i
      simp
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => exact Submodule.smul_mem _ a hx

theorem Design.reindex (hD : Design ι N m B) (e : ι ≃ κ) : Design κ N m B := by
  classical
  obtain ⟨W, hw, hW⟩ := hD
  refine ⟨W.image (fun w => w ∘ e.symm), card_image_le.trans hw, ?_⟩
  intro f hf c hc hs x
  have H := hW _ (cross_reindex e hf) c hc
    (fun w h => hs _ (mem_image_of_mem _ h)) (x ∘ e)
  simpa [Function.comp_assoc] using H

end HyperbolicCross
