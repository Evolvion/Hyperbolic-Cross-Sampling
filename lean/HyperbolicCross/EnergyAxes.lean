import HyperbolicCross.EnergyProduct
import HyperbolicCross.Design

/-!
# Relabelling the axes of a mean-square inequality
-/

open MeasureTheory AddCircle

noncomputable section
namespace HyperbolicCross.Energy

variable {ι κ : Type} [Fintype ι] [Fintype κ] {δ A : ℝ}

/-- The zero-dimensional product consists of a single point. -/
theorem estimate_empty (ι : Type) [Fintype ι] [IsEmpty ι] : Estimate ι (1/2) 1 := by
  intro N _ f _ E _ he
  have he' : E = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hf := Set.eq_univ_of_forall (fun y => (Subsingleton.elim x y) ▸ hx : ∀ y, y ∈ E)
    rw [hf, probReal_univ] at he
    norm_num at he
  simp [he', mass]

omit [Fintype ι] [Fintype κ] in
theorem axes_eq (e : ι ≃ κ) :
    ⇑(MeasurableEquiv.piCongrLeft (fun _ : κ => UnitAddCircle) e) =
      fun x : ι → UnitAddCircle => x ∘ e.symm := by
  funext x i
  change Equiv.piCongrLeft (fun _ : κ => UnitAddCircle) e x i = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp

/-- Every permutation of the coordinates preserves the probability measure. -/
theorem axes_preserve (e : ι ≃ κ) :
    MeasurePreserving (fun x : ι → UnitAddCircle => x ∘ e.symm)
      (torusMeasure ι) (torusMeasure κ) := by
  have he := measurePreserving_piCongrLeft
    (fun _ : κ => (haarAddCircle : Measure UnitAddCircle)) e
  rw [axes_eq] at he
  exact he

theorem axes_integral (e : ι ≃ κ) (f : (κ → UnitAddCircle) → ℝ) :
    (∫ x, f (x ∘ e.symm) ∂torusMeasure ι) = ∫ y, f y ∂torusMeasure κ := by
  have he := axes_preserve e
  have hme : MeasurableEmbedding (fun x : ι → UnitAddCircle => x ∘ e.symm) := by
    rw [← axes_eq e]
    exact MeasurableEquiv.measurableEmbedding _
  exact he.integral_comp hme f

theorem Estimate.reindex (h : Estimate ι δ A) (e : ι ≃ κ) : Estimate κ δ A := by
  intro N hn f hf E hE he
  let p : (ι → UnitAddCircle) → (κ → UnitAddCircle) := fun x => x ∘ e.symm
  have hp := axes_preserve e
  have hmass : (torusMeasure ι).real (p ⁻¹' E) = (torusMeasure κ).real E := by
    exact congrArg ENNReal.toReal (hp.measure_preimage hE.nullMeasurableSet)
  have he' : MeasurableSet (p ⁻¹' E) := hp.measurable hE
  have ht := h N hn _ (cross_reindex e hf) _ he' (hmass.trans_le he)
  rw [hmass, ← integral_indicator he'.compl] at ht
  rw [← integral_indicator hE.compl]
  have hmul := axes_integral e (Eᶜ.indicator (fun y => ‖f y‖^2))
  have hid : (∫ x, ((p ⁻¹' E)ᶜ).indicator (fun z => ‖f (p z)‖^2) x ∂torusMeasure ι) =
      (∫ y, Eᶜ.indicator (fun y => ‖f y‖^2) y ∂torusMeasure κ) := by
    exact hmul
  rw [hid] at ht
  exact (axes_integral e (fun y => ‖f y‖^2)).symm.trans_le ht

end HyperbolicCross.Energy
