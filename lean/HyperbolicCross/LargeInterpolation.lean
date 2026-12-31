import HyperbolicCross.LargeChords
import Mathlib.LinearAlgebra.Lagrange

/-!
# Lagrange interpolation against a regular polygon

Differentiating `X^n - 1` at a root gives the product of its distances to
the remaining roots, exactly `n`. The resulting factor in each Lagrange
basis estimate cancels the number of sample points.
-/

open AddCircle Polynomial Finset
noncomputable section
namespace HyperbolicCross.Large

variable {n : ℕ} {v : Fin n → ℂ} {q c : ℝ} {z : ℂ}

/-- The reference nodes are exactly the roots of `X^n - 1`. -/
lemma polygon_nodal (hn : 0 < n) :
    Lagrange.nodal univ (fun i : Fin n => turn (tick i)) = X^n - 1 := by
  have hd : (1 : ℂ[X]).degree < (X^n : ℂ[X]).degree := by simp [hn]
  apply eq_of_degree_le_of_eval_index_eq univ tick_injective.injOn
  · rw [Lagrange.degree_nodal]
  · rw [Lagrange.degree_nodal, degree_sub_eq_left_of_degree_lt hd,
      degree_X_pow, card_univ, Fintype.card_fin]
  · rw [Lagrange.nodal_monic, leadingCoeff_sub_of_degree_lt hd, monic_X_pow]
  · intro i hi
    rw [Lagrange.eval_nodal_at_node (v := fun j : Fin n => turn (tick j)) hi, eval_sub, eval_X_pow, tick_root, eval_one, sub_self]

/-- At every regular node the product of the other chord lengths is `n`. -/
lemma polygon_denominator (i : Fin n) :
    ∏ j ∈ univ.erase i, ‖turn (tick i) - turn (tick j)‖ = (n:ℝ) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have he := Lagrange.eval_nodal_derivative_eval_node_eq
    (v := fun j : Fin n => turn (tick j)) (mem_univ i)
  rw [polygon_nodal hn, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
    eval_mul, eval_C, eval_X_pow, Lagrange.eval_nodal] at he
  rw [← norm_prod, ← he, norm_mul, Complex.norm_natCast, norm_pow, turn_norm, one_pow, mul_one]

lemma denominator_bound (hq : 0 < q)
    (hsep : ∀ i j, q*‖turn (tick i) - turn (tick j)‖ ≤ ‖v i - v j‖) (i : Fin n) :
    q^(n-1)*n ≤ ∏ j ∈ univ.erase i, ‖v i - v j‖ := by
  calc
    _ = ∏ j ∈ univ.erase i, q*‖turn (tick i) - turn (tick j)‖ := by
      rw [prod_mul_distrib, prod_const, polygon_denominator, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hsep i j)

lemma basis_bound (hq : 0 < q) (hv : ∀ i, ‖v i‖ = 1)
    (hsep : ∀ i j, q*‖turn (tick i) - turn (tick j)‖ ≤ ‖v i - v j‖)
    (hz : ‖z‖ = 1) (i : Fin n) :
    ‖(Lagrange.basis univ v i).eval z‖ ≤ (2/q)^(n-1)/n := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hu : (∏ j ∈ univ.erase i, ‖z-v j‖) ≤ (2:ℝ)^(n-1) := by
    calc
      _ ≤ ∏ _j ∈ univ.erase i, (2:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
        exact (norm_sub_le _ _).trans (by rw [hz, hv]; norm_num)
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hl := denominator_bound hq hsep i
  have hp : 0 < q^(n-1)*(n:ℝ) := by positivity
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X, norm_prod, norm_mul, norm_inv, prod_mul_distrib, prod_inv_distrib]
  calc
    _ ≤ (q^(n-1)*n)⁻¹ * 2^(n-1) :=
      mul_le_mul ((inv_le_inv₀ (hp.trans_le hl) hp).mpr hl) hu
        (prod_nonneg fun _ _ => norm_nonneg _) (inv_nonneg.mpr hp.le)
    _ = _ := by rw [div_pow, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- The factor `n` from the exact denominator cancels the `n` terms in the
interpolating polynomial. -/
theorem interpolation_bound {p : Polynomial ℂ} (hd : p.natDegree < n)
    (hq : 0 < q) (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ = 1)
    (hsep : ∀ i j, q*‖turn (tick i) - turn (tick j)‖ ≤ ‖v i - v j‖)
    (hval : ∀ i, ‖p.eval (v i)‖ ≤ c) (hz : ‖z‖ = 1) :
    ‖p.eval z‖ ≤ (2/q)^(n-1)*c := by
  have hn := Nat.zero_lt_of_lt hd
  have hinj : Function.Injective v := by
    intro i j h
    apply tick_injective
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have hl := hsep i j
    rw [h, sub_self, norm_zero] at hl
    exact nonpos_of_mul_nonpos_right hl hq
  have hdeg : p.degree < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hd)
  have he := Lagrange.eq_interpolate hinj.injOn hdeg
  nth_rw 1 [he]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  calc
    _ ≤ ∑ i : Fin n, ‖eval z (C (p.eval (v i)) * Lagrange.basis univ v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, c*((2/q)^(n-1)/n) := by
      refine sum_le_sum (fun i _ => ?_)
      rw [eval_mul, eval_C, norm_mul]
      exact mul_le_mul (hval i) (basis_bound hq hv hsep hz i) (norm_nonneg _) hc
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
        mul_div_cancel₀ _ (by positivity), mul_comm]

end HyperbolicCross.Large
