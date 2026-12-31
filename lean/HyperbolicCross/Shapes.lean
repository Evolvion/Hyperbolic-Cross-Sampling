import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The free coordinates range over a cube of integer levels. A final coordinate
spends the remaining budget so that all level sums are exactly L. Distinct
shapes have small overlap, and summing a whole row costs only a dimension
factor times the geometric spacing parameter.
-/

namespace HyperbolicCross

open Finset

/-- The first h coordinates label the possible shapes. -/
abbrev Grid (h K : ℕ) := Fin h → Fin (K+1)

/-- The extra coordinate, indexed by none, carries the unused resolution. -/
def shape {h K : ℕ} (L t : ℕ) (u : Grid h K) : Option (Fin h) → ℕ
  | none => L - ∑ i, 2 * t * (u i).val
  | some i => 2 * t * (u i).val

theorem grid_card (h K : ℕ) : Fintype.card (Grid h K) = (K+1)^h := by
  simp [Grid]

theorem shape_sum {h K L t : ℕ} (hL : 2*t*h*K ≤ L) (u : Grid h K) :
    (∑ i, shape L t u i) = L := by
  rw [Fintype.sum_option]
  apply Nat.sub_add_cancel
  calc
    (∑ i, 2 * t * (u i).val) ≤ ∑ _ : Fin h, 2 * t * K :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (u i).isLt)
    _ = 2*t*h*K := by simp [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ L := hL

/-- Distance between natural-number levels, without passing through ℤ. -/
def levelGap (i j : ℕ) : ℕ := (i-j) + (j-i)

/-- An overlap bound for the product of two tensor peaks gains a factor
of at least 2^t for each unit of distance between their grid indices. -/
theorem shape_separation {h K L t : ℕ} (hL : 2*t*h*K ≤ L) (u v : Grid h K) :
    L + t * (∑ i, levelGap (u i).val (v i).val) ≤
       ∑ i, max (shape L t u i) (shape L t v i) := by
  have pair (x y : ℕ) : 2 * max (2*t*x) (2*t*y) =
      2*t*x + 2*t*y + 2*t*levelGap x y := by
    have hh : 2 * max x y = x + y + levelGap x y := by unfold levelGap; omega
    rw [Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.mul_comm 2 (2*t),
        Nat.mul_assoc, hh, Nat.mul_add, Nat.mul_add]
  have hs : 2 * (∑ i, max (shape L t u (some i)) (shape L t v (some i))) =
      (∑ i, shape L t u (some i)) + (∑ i, shape L t v (some i)) +
      2*t * (∑ i, levelGap (u i).val (v i).val) := by
    simp only [shape, mul_sum, pair, sum_add_distrib]
  have hu := shape_sum hL u
  have hv := shape_sum hL v
  rw [Fintype.sum_option] at hu hv ⊢
  rw [Nat.mul_assoc 2 t] at hs
  omega

lemma shape_geometric {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2) (n : ℕ) :
    (∑ j ∈ range n, q^j) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ]
    linarith [mul_le_mul_of_nonneg_left ih h0]

/-- At most one central term and two geometric tails occur in each coordinate. -/
lemma shape_coordinate {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2)
    {K : ℕ} (i : Fin (K+1)) :
    (∑ j : Fin (K+1), q ^ levelGap i.val j.val) ≤ 1 + 4*q := by
  have hi := i.isLt
  have left : (∑ j ∈ range (i.val+1), q ^ levelGap i.val j) =
      q * (∑ j ∈ range i.val, q^j) + 1 := by
    rw [← geom_sum_succ, ← sum_range_reflect (fun j => q^j) (i.val+1)]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    congr 1
    unfold levelGap
    omega
  have right : (∑ j ∈ range (K-i.val), q ^ levelGap i.val (i.val+1+j)) =
      q * (∑ j ∈ range (K-i.val), q^j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_succ']
    congr 1
    unfold levelGap
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j => q ^ levelGap i.val j)]
  rw [show range (K+1) = range (i.val+1+(K-i.val)) by congr 1; omega, sum_range_add, left, right]
  linarith [mul_le_mul_of_nonneg_left (shape_geometric h0 h1 i.val) h0,
    mul_le_mul_of_nonneg_left (shape_geometric h0 h1 (K-i.val)) h0]

lemma shape_growth {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2) (h : ℕ) :
    (1+4*q)^h ≤ 1 + ((5:ℝ)^h - 1) * q := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h5 : 1 ≤ (5:ℝ)^h := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_right ih (by positivity)) ?_
    have he : 0 ≤ ((5:ℝ)^h - 1) * q * (1-q) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h5) h0) (by linarith)
    linarith only [he]

/-- Off-diagonal geometric sum, uniform in the side length of the cube. -/
lemma shape_tail {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2)
    {h K : ℕ} (u : Grid h K) :
    (∑ v ∈ univ.erase u, q ^ (∑ i, levelGap (u i).val (v i).val)) ≤ 5^h * q := by
  let f (i : Fin h) (j : Fin (K+1)) := q ^ levelGap (u i).val j.val
  let g (v : Grid h K) := q ^ (∑ i, levelGap (u i).val (v i).val)
  have diag : g u = 1 := by simp [g, levelGap]
  have hfull : (∑ v, g v) ≤ 1 + ((5:ℝ)^h - 1)*q := by
    calc
      (∑ v, g v) = ∏ i, ∑ j, f i j := by
        rw [Fintype.prod_sum f]
        exact sum_congr rfl fun v _ => (prod_pow_eq_pow_sum univ
            (fun i => levelGap (u i).val (v i).val) q).symm
      _ ≤ ∏ _ : Fin h, (1+4*q) := prod_le_prod₀
          (fun i _ => sum_nonneg fun _ _ => pow_nonneg h0 _)
          (fun i _ => shape_coordinate h0 h1 (u i))
      _ = (1+4*q)^h := by simp
      _ ≤ _ := shape_growth h0 h1 h
  rw [← sum_erase_add univ g (mem_univ u), diag] at hfull
  change (∑ v ∈ univ.erase u, g v) ≤ 5^h * q
  linarith

/-- Uniform row bound for the geometric envelope of pairwise overlaps. -/
theorem shape_row {h K L t : ℕ} (hL : 2*t*h*K ≤ L) (ht : 1 ≤ t) (u : Grid h K) :
    (∑ v ∈ Finset.univ.erase u,
      ((2:ℝ)^(∑ i, max (shape L t u i) (shape L t v i)))⁻¹) ≤
      ((2:ℝ)^L)⁻¹ * ((5:ℝ)^h * ((2:ℝ)^t)⁻¹) := by
  have ht2 : (2:ℝ) ≤ 2^t := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) ht
  have hq : ((2:ℝ)^t)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ht2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shape_tail (by positivity) hq u)
    (show 0 ≤ ((2:ℝ)^L)⁻¹ by positivity))
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_add]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (shape_separation hL u v))

end HyperbolicCross

