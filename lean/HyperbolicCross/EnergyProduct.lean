import HyperbolicCross.EnergyDefs

/-!
# Fubini with one designated axis of the Fourier cross
-/

open MeasureTheory AddCircle UnitAddTorus

noncomputable section
namespace HyperbolicCross.Energy

variable {ι : Type} [Fintype ι] {N : ℕ}

omit [Fintype ι] in
theorem continuous_assemble :
    Continuous (fun z : UnitAddCircle × (ι → UnitAddCircle) => assemble z.1 z.2) := by
  refine continuous_pi fun i => ?_
  cases i with
  | none => exact continuous_fst
  | some i => exact (continuous_apply i).comp continuous_snd

theorem measurable_assemble :
    Measurable (fun z : UnitAddCircle × (ι → UnitAddCircle) => assemble z.1 z.2) :=
  continuous_assemble.measurable

theorem integral_assemble {f : (Option ι → UnitAddCircle) → ℝ}
    (hi : Integrable f (torusMeasure (Option ι))) :
    (∫ z, f z ∂torusMeasure (Option ι)) =
      ∫ y, ∫ x, f (assemble y x) ∂torusMeasure ι ∂haarAddCircle := by
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => UnitAddCircle)).symm
  have he : MeasurePreserving e ((torusMeasure ι).prod haarAddCircle) (torusMeasure (Option ι)) :=
    ⟨e.measurable, Measure.pi_map_piOptionEquivProd
      (fun _ : Option ι => (haarAddCircle : Measure UnitAddCircle))⟩
  have heq : ∀ (x : ι → UnitAddCircle) (y : UnitAddCircle), e (x,y) = assemble y x := by
    intro x y
    funext j
    cases j <;> rfl
  rw [← he.integral_comp' f, integral_prod_symm (fun z => f (e z))
    ((he.integrable_comp_emb e.measurableEmbedding).mpr hi)]
  simp_rw [heq]

end HyperbolicCross.Energy
