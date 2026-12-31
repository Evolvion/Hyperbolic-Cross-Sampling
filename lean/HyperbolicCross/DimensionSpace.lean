import HyperbolicCross.EnergyFourier
import HyperbolicCross.Phase

/-!
# Dimension and injective sampling of the Fourier cross

The Fourier coefficient functionals separate the distinct modes. Restricting
to a norming set gives an injection into the space of sampled values.
-/

open UnitAddTorus Module

noncomputable section

namespace HyperbolicCross

variable {ι : Type} [Fintype ι] {N : ℕ} {W : Finset (ι → UnitAddCircle)} {B : ℝ}

namespace Energy

private def character (ι : Type) [Fintype ι] (N : ℕ)
    (k : spectrum ι N) (x : ι → UnitAddCircle) : ℂ := mFourier k.val x

private theorem characters_independent (ι : Type) [Fintype ι] (N : ℕ) :
    LinearIndependent ℂ (character ι N) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg k
  have hc (l : spectrum ι N) : Continuous (g l • character ι N l) :=
    continuous_const.mul (mFourier l.val).continuous
  have hh := congrArg (fun f => coeff f k.val) hg
  rw [coeff_sum _ _ (fun l _ => hc l)] at hh
  have hchar (l : spectrum ι N) :
      coeff (character ι N l) k.val = if l = k then 1 else 0 := by
    simpa only [Subtype.val_inj] using! coeff_mode l.val k.val
  simp only [coeff_smul, hchar, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  simpa only [coeff, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero] using hh

/-- The actual complex dimension equals the number of admissible frequencies. -/
theorem cross_finrank (ι : Type) [Fintype ι] (N : ℕ) :
    finrank ℂ (crossSpace ι N) = (spectrum ι N).card := by
  have he : crossSpace ι N = Submodule.span ℂ (Set.range (character ι N)) := by
    unfold crossSpace
    congr 1
    ext f
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, mem_spectrum.mpr hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, mem_spectrum.mp k.property, rfl⟩
  rw [he, finrank_span_eq_card (characters_independent ι N), Fintype.card_coe]

/-- Evaluation on a finite sample set. -/
def sampleMap (N : ℕ) (W : Finset (ι → UnitAddCircle)) :
    crossSpace ι N →ₗ[ℂ] (W → ℂ) where
  toFun f w := f.val w.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spectrum_card_of_injective (hi : Function.Injective (sampleMap N W)) :
    (spectrum ι N).card ≤ W.card := by
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [cross_finrank, Module.finrank_pi, Fintype.card_coe] at h

end Energy

theorem CNorms.injective (hW : CNorms N W B) : Function.Injective (Energy.sampleMap N W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hs (w) (hw : w ∈ W) : ‖f.val w‖ ≤ 0 := by
    have he : f.val w = 0 := congrFun hf ⟨w, hw⟩
    rw [he, norm_zero]
  apply Subtype.ext
  funext x
  have h := hW f.val f.property 0 le_rfl hs x
  rw [mul_zero] at h
  exact norm_le_zero_iff.mp h

theorem CNorms.spectrum_card (hW : CNorms N W B) : (Energy.spectrum ι N).card ≤ W.card :=
  Energy.spectrum_card_of_injective hW.injective

/-- The real and complex formulations use the same loss. -/
theorem Norms.complex (hW : Norms N W B) : CNorms N W B :=
  norms_iff_complex.mp hW

theorem Norms.spectrum_card (hW : Norms N W B) : (Energy.spectrum ι N).card ≤ W.card :=
  hW.complex.spectrum_card

end HyperbolicCross
