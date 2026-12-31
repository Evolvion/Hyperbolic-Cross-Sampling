import HyperbolicCross.Atoms

/-!
# From norming sets to Remez bounds

The Temlyakov–Tikhonov translation argument uses Haar probability and the
translation invariance of the polynomial space. The exceptional set can
include any null set where the almost-everywhere bound fails.
-/

open MeasureTheory AddCircle UnitAddTorus

noncomputable section

namespace HyperbolicCross

/-- A finite norming set for real-valued polynomials in the frequency cross. -/
def Norms {ι : Type} [Fintype ι] (N : ℕ) (W : Finset (ι → UnitAddCircle)) (B : ℝ) : Prop :=
  ∀ f : (ι → UnitAddCircle) → ℝ, (fun x => (f x : ℂ)) ∈ crossSpace ι N →
    ∀ c : ℝ, 0 ≤ c → (∀ w ∈ W, |f w| ≤ c) → ∀ x, |f x| ≤ B * c

/-- The Remez inequality with exceptional mass at most b and constant B. -/
def Controls (ι : Type) [Fintype ι] (N : ℕ) (b B : ℝ) : Prop :=
  ∀ f : (ι → UnitAddCircle) → ℝ, (fun x => (f x : ℂ)) ∈ crossSpace ι N →
    ∀ E, MeasurableSet E → (torusMeasure ι).real E ≤ b →
    ∀ c : ℝ, 0 ≤ c → (∀ᵐ x ∂torusMeasure ι, x ∉ E → |f x| ≤ c) → ∀ x, |f x| ≤ B * c

variable {ι : Type} [Fintype ι] {N : ℕ} {W : Finset (ι → UnitAddCircle)} {b B : ℝ}

/-- Translation multiplies each Fourier mode by a fixed scalar. -/
theorem translate_mem (z : ι → UnitAddCircle) {f : (ι → UnitAddCircle) → ℂ}
    (hf : f ∈ crossSpace ι N) : (fun x => f (x + z)) ∈ crossSpace ι N := by
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨k, hk, rfl⟩
    have he : (fun x => mFourier k (x + z)) =
        mFourier k z • (fun x : ι → UnitAddCircle => mFourier k x) := by
      funext x
      simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
        toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    rw [he]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨k, hk, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => exact Submodule.smul_mem _ a hx

/-- Some common translate of all sampling points avoids the given set. -/
theorem exists_shift_avoiding (W : Finset (ι → UnitAddCircle)) (hbudget : b * W.card < 1)
    (F : Set (ι → UnitAddCircle)) (hF : (torusMeasure ι).real F ≤ b) :
    ∃ z, ∀ w ∈ W, w + z ∉ F := by
  let bad (w : ι → UnitAddCircle) := (fun z => w + z) ⁻¹' F
  have hm (w) : (torusMeasure ι).real (bad w) ≤ b := by
    unfold bad
    rw [measureReal_def, measure_preimage_add]
    exact hF
  have hlt : (torusMeasure ι).real (⋃ w ∈ W, bad w) < 1 := calc
    _ ≤ ∑ w ∈ W, (torusMeasure ι).real (bad w) := measureReal_biUnion_finset_le W bad
    _ ≤ ∑ _w ∈ W, b := Finset.sum_le_sum (fun w _ => hm w)
    _ < 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact hbudget
  have hne : (⋃ w ∈ W, bad w) ≠ Set.univ := by
    intro h
    rw [h, probReal_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  exact ⟨z, fun w hw hit => hz (Set.mem_iUnion₂.mpr ⟨w, hw, hit⟩)⟩

/-- Transfer the norming constant unchanged under the strict mass budget. -/
theorem Norms.controls (h : Norms N W B) (hbudget : b * W.card < 1) :
    Controls ι N b B := by
  intro f hf E _hE hb c hc hbound x
  let D := {y | ¬ (y ∉ E → |f y| ≤ c)}
  have hD : (torusMeasure ι).real D = 0 := by
    rw [measureReal_def, show torusMeasure ι D = 0 from ae_iff.mp hbound, ENNReal.toReal_zero]
  have hF : (torusMeasure ι).real (E ∪ D) ≤ b := by
    apply (measureReal_union_le E D).trans
    rwa [hD, add_zero]
  obtain ⟨z, hz⟩ := exists_shift_avoiding W hbudget (E ∪ D) hF
  have hp (w) (hw : w ∈ W) : |f (w + z)| ≤ c := by
    have hout : w + z ∉ E := fun he => hz w hw (Or.inl he)
    have hgood : w + z ∉ D := fun hd => hz w hw (Or.inr hd)
    exact (not_not.mp hgood) hout
  simpa only [sub_add_cancel] using h (fun t => f (t + z)) (translate_mem z hf) c hc hp (x - z)

end HyperbolicCross
