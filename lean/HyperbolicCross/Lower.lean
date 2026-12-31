import HyperbolicCross.Transfer
import HyperbolicCross.Shapes
import HyperbolicCross.Parameters
import HyperbolicCross.Weighting

/-!
# Sampling and exceptional-set obstructions

The space in all the statements below is the actual Fourier span on a probability
torus. Its distinguished coordinate carries unused resolution in the shape grid.
-/

noncomputable section
namespace HyperbolicCross

open Finset MeasureTheory

abbrev Axes (h : ℕ) := Option (Fin h)

variable {h N m L t K : ℕ} {B b η : ℝ} {W : Finset (Axes h → UnitAddCircle)}

/-- The rows of the integrated overlap matrix obey a common upper bound. -/
theorem overlap_row (hL : 2*t*h*K ≤ L) (ht : 1 ≤ t) (u : Grid h K) :
    (∑ v ∈ univ.erase u, ∫ x, atom (shape L t u) x * atom (shape L t v) x
      ∂torusMeasure (Axes h)) ≤ ((2:ℝ)^L)⁻¹ * (5^h * ((2:ℝ)^t)⁻¹) :=
  (sum_le_sum fun v _ => atom_overlap (shape L t u) (shape L t v)).trans (shape_row hL ht u)

/-- A translated sum of shape squares remains in the specified frequency cross. -/
theorem witness_mem (hL : 2*t*h*K ≤ L) (hN : 2^L * 2^(h+1) ≤ N)
    (c : Grid h K → ℝ) (z : Axes h → UnitAddCircle) :
    (fun x => ((∑ i, c i * atom (shape L t i) (x+z)^2 : ℝ) : ℂ)) ∈
      crossSpace (Axes h) N := by
  have aux : ∀ i : Grid h K,
      (fun x => ((atom (shape L t i) (x+z)^2 : ℝ) : ℂ)) ∈ crossSpace (Axes h) N := by
    intro i
    apply atom_shift_sq_mem
    simpa only [shape_sum hL i, Axes, Fintype.card_option, Fintype.card_fin] using hN
  have hm := Submodule.sum_mem (crossSpace (Axes h) N) (t := univ)
    (fun i _ => Submodule.smul_mem _ (c i : ℂ) (aux i))
  convert hm using 1
  funext x
  simp [Finset.sum_apply, Pi.smul_apply]

/-- Every sample set must pay for all the shapes, discounted by their row cost. -/
theorem Norms.finiteBounds (hW : Norms N W B) (hcard : W.card ≤ m) :
    FiniteBounds h N m B := by
  intro L t K ht hL hN
  let p (u : Grid h K) := atom (shape L t u)
  let a := ((2:ℝ)^L)⁻¹ * (5^h * ((2:ℝ)^t)⁻¹)
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨z, c, hc, hw, hpeak⟩ := weighted_peak
    (p := p) (fun u => atom_continuous _) (fun u => atom_nonneg _)
    (fun u => atom_le_one _) ha (overlap_row hL ht) W
  let f (x : Axes h → UnitAddCircle) := ∑ i, c i * p i (x+z)^2
  have nn (x) : 0 ≤ f x :=
    sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
  have hs : ∑ i, c i ≤ B := by
    have H := hW f (witness_mem hL hN c z) 1 zero_le_one
      (fun w h => (abs_of_nonneg (nn w)).le.trans (hw w h)) (-z)
    rw [abs_of_nonneg (nn _)] at H
    simpa only [f, neg_add_cancel, p, atom_zero, one_pow, mul_one] using H
  rw [grid_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hpeak
  rw [mul_assoc (m : ℝ)]
  exact hpeak.trans (mul_le_mul hs
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ha) _)
    (by positivity) ((sum_nonneg fun i _ => (hc i).le).trans hs))

/-- Lower bound with natural logarithms, uniform over the entire sampling budget. -/
theorem Norms.log_bound (hW : Norms N W B) (hcard : W.card ≤ m)
    (hh : 1 ≤ h) (hN : 2^(2*(h+1)) ≤ N) (hm : N ≤ m) (hB : 0 ≤ B) :
    (1+Real.log N / (1+Real.log ((m:ℝ)/N)))^h ≤ 2*(43*(h:ℝ)^2)^h*B :=
  sampling_log hh hN hm hB (hW.finiteBounds hcard)

/-- The lower half of the power-budget law for real polynomials. -/
theorem Norms.power_bound (hW : Norms N W B) (hcard : W.card ≤ m)
    (hh : 1 ≤ h) (hN : 2^(2*(h+1)) ≤ N) (hm : N ≤ m) (hB : 0 ≤ B)
    (hη : 0 < η) (hlarge : 1 ≤ η * Real.log N) (hbudget : (m:ℝ) ≤ (N:ℝ)^(1+η)) :
    (η⁻¹)^h ≤ 2*(86*(h:ℝ)^2)^h*B :=
  sampling_power hh hN hm hB (hW.finiteBounds hcard) hη hlarge hbudget

/-- The same shapes without weights force loss on a measurable exceptional set. -/
theorem Controls.finite_bound (hC : Controls (Axes h) N b B)
    (ht : 1 ≤ t) (hL : 2*t*h*K ≤ L) (hN : 2^L * 2^(h+1) ≤ N)
    (hmass : ((K:ℝ)+1)^h * (((2:ℝ)^L)⁻¹ * (5^h * ((2:ℝ)^t)⁻¹)) ≤ b) :
    ((K:ℝ)+1)^h ≤ 2*B := by
  let p (u : Grid h K) := atom (shape L t u)
  let f (x : Axes h → UnitAddCircle) := ∑ i, p i x^2
  let E := {x | 2 < f x}
  have hc : ∀ i, Continuous (p i) := fun i => atom_continuous _
  have hf : Continuous f := by unfold f; fun_prop
  have he : MeasurableSet E := (isOpen_lt continuous_const hf).measurableSet
  have hvol := visible_volume (p := p) hc (fun u => atom_nonneg _)
    (fun u => atom_le_one _) (overlap_row hL ht)
  rw [grid_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hvol
  have hm : (fun x => (f x : ℂ)) ∈ crossSpace (Axes h) N := by
    simpa only [f, p, one_mul, add_zero] using witness_mem hL hN (fun _ => 1) 0
  have nn (x) : 0 ≤ f x := sum_nonneg fun _ _ => sq_nonneg _
  have H := hC f hm E he (hvol.trans hmass) 2 (by norm_num)
    (Filter.Eventually.of_forall fun x hx =>
      (abs_of_nonneg (nn x)).le.trans (le_of_not_gt hx)) 0
  rw [abs_of_nonneg (nn _), mul_comm B] at H
  simpa only [f, p, atom_zero, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    grid_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using H

end HyperbolicCross
