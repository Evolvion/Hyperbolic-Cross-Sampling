import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Scalar bounds for propagation after removing dense tiles

The density powers combine exactly at order four. A polynomial in the
normalized mass is absorbed by enlarging the exponential constant.
-/

open Real
noncomputable section
namespace HyperbolicCross.Kernel

variable {K A l b t P M X Y : ℝ}

/-- Taking the square root halves the density exponent from 5/4 to 5/8. -/
private theorem dense_root (hA : 1 ≤ A) (hl : 0 < l) (hb : 0 ≤ b) (hY : 0 ≤ Y) :
    √((2*b/l)*(2*A/l)^(1/4:ℝ)*Y^2) ≤ √b * (2*A*l^(-(5:ℝ)/8)*Y) := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hc : 2 * (2*A)^(1/4:ℝ) ≤ (2*A)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith)
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)) (by positivity) (by positivity)
  have he : (l^(-(5:ℝ)/8))^2 = (l^(1/4:ℝ) * l)⁻¹ := by
    rw [← Real.rpow_mul_natCast hl.le,
      show (-(5:ℝ)/8) * (↑(2:ℕ):ℝ) = -(1/4 + 1) by norm_num,
      Real.rpow_neg hl.le, Real.rpow_add_one hl.ne']
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Real.div_rpow (by positivity : 0 ≤ 2*A) hl.le, mul_pow, Real.sq_sqrt hb,
    mul_pow, mul_pow (2*A), he]
  calc
    _ = b * (2 * (2*A)^(1/4:ℝ) * (l^(1/4:ℝ) * l)⁻¹ * Y^2) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ _ := by gcongr

/-- At every order at least four, the loss from the dense contribution
leaves at least a quarter power of the sparsity parameter. -/
private theorem sparse_quarter (hA : 1 ≤ A) (hl : 0 < l) (hl1 : l ≤ 1) (hP : 4 ≤ P) :
    l^(-(5:ℝ)/8) * l^(1-1/(2*P)) * A^(1/(2*P)) ≤ l^((1:ℝ)/4) * A := by
  have hp : 1/(2*P) ≤ (1:ℝ)/8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [← Real.rpow_add hl]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith))
    (Real.rpow_le_self_of_one_le hA (by linarith)) (by positivity) (by positivity)


private theorem sparse_scale (hK : 1 ≤ K) (hA : 1 ≤ A) (hl : 0 < l) (hl1 : l ≤ 1)
    (hP : 4 ≤ P) (hM : 0 ≤ M) (hX : 0 ≤ X)
    (h : Y ≤ K*X + K*l^(1-1/(2*P))*A^(1/(2*P))*M) :
    l^(-(5:ℝ)/8) * Y ≤ K*A*(l^(-(5:ℝ)/8)*X + l^((1:ℝ)/4)*M) := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  calc
    _ ≤ l^(-(5:ℝ)/8) * (K*X + K*l^(1-1/(2*P))*A^(1/(2*P))*M) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = K*(l^(-(5:ℝ)/8)*X) +
        K*(l^(-(5:ℝ)/8)*l^(1-1/(2*P))*A^(1/(2*P)))*M := by ring
    _ ≤ K*(l^(-(5:ℝ)/8)*X)*A + K*(l^((1:ℝ)/4)*A)*M := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) hA)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sparse_quarter hA hl hl1 hP) hk.le) hM)
    _ = _ := by ring

private theorem dense_scale (hK : 1 ≤ K) (hA : 1 ≤ A) (hl : 0 < l) (hl1 : l ≤ 1)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (htb : t*b ≤ A) (hY : 0 ≤ Y) :
    Y + K*t*√b * (K*exp (K*t*b) * √((2*b/l)*(2*A/l)^(1/4:ℝ)*Y^2)) ≤
      (1+2*K^2) * A^2 * exp (K*A) * (l^(-(5:ℝ)/8)*Y) := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have he : exp (K*t*b) ≤ exp (K*A) := by
    rw [mul_assoc]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left htb hk.le)
  have hy : Y ≤ A^2 * exp (K*A) * (l^(-(5:ℝ)/8)*Y) := by
    refine le_trans (le_mul_of_one_le_left hY
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num : -(5:ℝ)/8 ≤ 0))) ?_
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (Real.one_le_exp (by positivity)))
  calc
    _ ≤ Y + K*t*√b * (K*exp (K*t*b) * (√b * (2*A*l^(-(5:ℝ)/8)*Y))) := by
      have := dense_root hA hl hb hY
      gcongr
    _ = Y + 2*K^2*(t*b)*A*exp (K*t*b)*(l^(-(5:ℝ)/8)*Y) := by
      ring_nf
      rw [Real.sq_sqrt hb]
    _ ≤ A^2 * exp (K*A) * (l^(-(5:ℝ)/8)*Y) +
        2*K^2*A*A*exp (K*A)*(l^(-(5:ℝ)/8)*Y) := by
      refine add_le_add hy ?_
      gcongr
    _ = _ := by ring


/-- Combination of the observed, sparse and dense terms before choosing
the density threshold. The constant depends only on the common input K. -/
theorem local_scalar (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, K ≤ C ∧ ∀ {A l b t P M X Y : ℝ},
      1 ≤ A → 0 < l → l ≤ 1 → 0 ≤ b → 0 ≤ t → t*b ≤ A → 4 ≤ P →
      0 ≤ M → 0 ≤ X → 0 ≤ Y → Y ≤ K*X + K*l^(1-1/(2*P))*A^(1/(2*P))*M →
      Y + K*t*√b * (K*exp (K*t*b) * √((2*b/l)*(2*A/l)^(1/4:ℝ)*Y^2)) ≤
        C * exp (C*A) * (l^(-(5:ℝ)/8)*X + l^((1:ℝ)/4)*M) := by
  let C := max ((1+2*K^2)*K) (K+3)
  have hc : (1+2*K^2)*K ≤ C := le_max_left _ _
  have he : K+3 ≤ C := le_max_right _ _
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨C, by linarith, ?_⟩
  intro A l b t P M X Y hA hl hl1 hb ht htb hP hM hX hY h
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hpow : A^3 * exp (K*A) ≤ exp (C*A) := by
    calc
      _ ≤ exp A ^ 3 * exp (K*A) := by
        have hle : A ≤ exp A := by linarith [Real.add_one_le_exp A]
        gcongr
      _ = exp ((K+3)*A) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ha.le)
  let Z := l^(-(5:ℝ)/8)*X + l^((1:ℝ)/4)*M
  have hz : 0 ≤ Z := by unfold Z; positivity
  refine (dense_scale hK hA hl hl1 hb ht htb hY).trans ?_
  calc
    _ ≤ (1+2*K^2) * A^2 * exp (K*A) * (K*A*Z) :=
      mul_le_mul_of_nonneg_left (sparse_scale hK hA hl hl1 hP hM hX h) (by positivity)
    _ = (1+2*K^2)*K * (A^3 * exp (K*A)) * Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hc hpow (by positivity) (by linarith)) hz

/-- Global propagation requires no density threshold. Both square roots
of the missing volume occur before the exponential constant is enlarged. -/
theorem crude_scalar (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, K ≤ C ∧ ∀ {b t X : ℝ}, 0 ≤ b → 0 ≤ t → 0 ≤ X →
      K*X + K*t*√b * (K*exp (K*t*b) * (√b*(K*X))) ≤ C * X * exp (C*t*b) := by
  let C := max (K+K^3) (K+1)
  have hc : K+K^3 ≤ C := le_max_left _ _
  have he : K+1 ≤ C := le_max_right _ _
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨C, by linarith, ?_⟩
  intro b t X hb ht hX
  have hp : 0 < C := by linarith
  have hpow : t*b * exp (K*t*b) ≤ exp (C*t*b) := by
    calc
      _ ≤ exp (t*b) * exp (K*t*b) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t*b)]) (by positivity)
      _ = exp ((K+1)*t*b) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  calc
    _ = K*X + K^3*X*(t*b * exp (K*t*b)) := by
      ring_nf
      rw [Real.sq_sqrt hb]
    _ ≤ K*X*exp (C*t*b) + K^3*X*exp (C*t*b) := add_le_add
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
      (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = (K+K^3)*X*exp (C*t*b) := by ring
    _ ≤ _ := by gcongr

end HyperbolicCross.Kernel
