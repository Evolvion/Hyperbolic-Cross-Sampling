import HyperbolicCross.Design

/-!
# Reduction from complex to real norm estimates

Use a separate scalar rotation at each evaluation point. This works for
upper bounds outside an exceptional set defined almost everywhere.
-/

open UnitAddTorus ComplexConjugate MeasureTheory

noncomputable section
namespace HyperbolicCross

variable {ι : Type} [Fintype ι] {N : ℕ} {W : Finset (ι → UnitAddCircle)} {b B : ℝ}

theorem conjugate_mem {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N) :
    (fun x => conj (f x)) ∈ crossSpace ι N := by
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k, hk, rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨-k, by simpa using hk, funext fun _ => mFourier_neg.symm⟩
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact (crossSpace ι N).zero_mem
  | add f g _ _ hx hy =>
    simpa [Pi.add_def] using (crossSpace ι N).add_mem hx hy
  | smul a f _ hx =>
    simpa [Pi.smul_def] using (crossSpace ι N).smul_mem (conj a) hx

theorem real_part_mem {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N) :
    (fun x => ((f x).re : ℂ)) ∈ crossSpace ι N := by
  have H := (crossSpace ι N).smul_mem ((2:ℂ)⁻¹)
    ((crossSpace ι N).add_mem hf (conjugate_mem hf))
  convert H using 1
  funext x
  rw [Complex.re_eq_add_conj, div_eq_inv_mul]
  rfl

theorem choose_phase (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ (a*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  have hn' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [div_self hn]
  · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn']
    simp

/-- A real polynomial dominated by |f|, attaining its value at a specified point. -/
theorem minorant {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N)
    (x : ι → UnitAddCircle) :
    ∃ g : (ι → UnitAddCircle) → ℝ, (fun y => (g y : ℂ)) ∈ crossSpace ι N ∧
      (∀ y, |g y| ≤ ‖f y‖) ∧ |g x| = ‖f x‖ := by
  obtain ⟨a, ha, hx⟩ := choose_phase (f x)
  refine ⟨fun y => (a * f y).re, real_part_mem ((crossSpace ι N).smul_mem a hf), ?_, ?_⟩
  · intro y
    exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le
      (mul_le_of_le_one_left (norm_nonneg _) ha))
  · simp only [hx, abs_norm]

theorem norms_iff_complex : Norms N W B ↔ CNorms N W B := by
  refine ⟨?_, CNorms.real⟩
  intro h f hf c hc hw x
  obtain ⟨g, hg, hmin, hx⟩ := minorant hf x
  rw [← hx]
  exact h g hg c hc (fun w hmem => (hmin w).trans (hw w hmem)) x

/-- Exceptional sets for complex polynomials. -/
def CControls (ι : Type) [Fintype ι] (N : ℕ) (b B : ℝ) : Prop :=
  ∀ f ∈ crossSpace ι N, ∀ E, MeasurableSet E → (torusMeasure ι).real E ≤ b →
    ∀ c : ℝ, 0 ≤ c → (∀ᵐ x ∂torusMeasure ι, x ∉ E → ‖f x‖ ≤ c) → ∀ x, ‖f x‖ ≤ B*c

theorem controls_iff_complex : Controls ι N b B ↔ CControls ι N b B := by
  constructor
  · intro h f hf E hE he c hc hw x
    obtain ⟨g, hg, hmin, hx⟩ := minorant hf x
    rw [← hx]
    exact h g hg E hE he c hc (hw.mono fun w hmem hE' =>
      (hmin w).trans (hmem hE')) x
  · intro h f hf E hE he c hc hw x
    simpa using h _ hf E hE he c hc (by simpa using hw) x

end HyperbolicCross
