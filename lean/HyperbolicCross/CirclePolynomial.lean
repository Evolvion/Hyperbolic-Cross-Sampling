import HyperbolicCross.Slicing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Algebraic form of a one-dimensional Fourier polynomial

Multiplying by the degree-`m` character removes the negative frequencies.
On the unit circle this leaves the absolute value unchanged.
-/

noncomputable section
namespace HyperbolicCross

open AddCircle Polynomial

lemma circle_fourier_nat (m : ℕ) (t : UnitAddCircle) :
    fourier (m:ℤ) t = (toCircle t : ℂ)^m := by
  induction m with
  | zero => rw [Nat.cast_zero, fourier_zero, pow_zero]
  | succ m ih => rw [Nat.cast_succ, fourier_add, ih, fourier_one, pow_succ]

/-- Every trigonometric polynomial of bandwidth `m` has an algebraic
representative of degree at most `2m` after multiplying by `z^m`. -/
theorem circle_polynomial {m : ℕ} {v : UnitAddCircle → ℂ} (hv : v ∈ circleSpace m) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2*m ∧ ∀ t : UnitAddCircle,
      p.eval (toCircle t : ℂ) = (toCircle t : ℂ)^m * v t := by
  unfold circleSpace at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, hk, rfl⟩ := hv
    refine ⟨X^((m:ℤ)+k).toNat, ?_, ?_⟩
    · rw [natDegree_X_pow]
      omega
    · intro t
      rw [eval_X_pow, ← circle_fourier_nat, Int.toNat_of_nonneg (by omega),
        fourier_add, circle_fourier_nat]
  | zero => exact ⟨0, by simp, fun t => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨p,hp,he⟩ := hv
    obtain ⟨q,hq,hf⟩ := hw
    refine ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), fun t => ?_⟩
    rw [eval_add, he, hf, Pi.add_apply, mul_add]
  | smul a v _ hv =>
    obtain ⟨p,hp,he⟩ := hv
    refine ⟨C a*p, natDegree_mul_le.trans ?_, fun t => ?_⟩
    · rwa [natDegree_C, zero_add]
    · rw [eval_mul, eval_C, he, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The transformation preserves the modulus pointwise. -/
theorem circle_polynomial_norm {m : ℕ} {v : UnitAddCircle → ℂ} (hv : v ∈ circleSpace m) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2*m ∧ ∀ t : UnitAddCircle,
      ‖p.eval (toCircle t : ℂ)‖ = ‖v t‖ := by
  obtain ⟨p,hp,he⟩ := circle_polynomial hv
  refine ⟨p,hp,fun t => ?_⟩
  rw [he, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]

end HyperbolicCross
