import HyperbolicCross.Lower

/-!
# Moments of a spaced dyadic layer

Use spacing 2t for the integer moment of order t+1. In a product of t+1
peaks retain one anchor and the peak furthest from it. Shape separation
bounds the integral of the two retained factors by a product of geometric
weights, one for each of the t remaining indices.
-/

open MeasureTheory Finset

noncomputable section

namespace HyperbolicCross.Moments

variable {h K L t : ℕ}

private def distance (u v : Grid h K) : ℕ :=
  ∑ i, levelGap (u i).val (v i).val

private def weight (u v : Grid h K) : ℝ := (1 / 2 : ℝ) ^ distance u v

private theorem row (u : Grid h K) : (∑ v, weight u v) ≤ (3 : ℝ) ^ h := by
  let f (i : Fin h) (j : Fin (K+1)) := (1 / 2 : ℝ) ^ levelGap (u i).val j.val
  calc
    _ = ∏ i, ∑ j, f i j := by
      rw [Fintype.prod_sum f]
      exact sum_congr rfl fun v _ => (prod_pow_eq_pow_sum univ
        (fun i => levelGap (u i).val (v i).val) (1 / 2 : ℝ)).symm
    _ ≤ ∏ _ : Fin h, (3 : ℝ) := by
      refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => by unfold f; positivity) ?_
      intro i _
      exact (shape_coordinate (q := 1 / 2) (by norm_num) le_rfl (u i)).trans (by norm_num)
    _ = _ := by simp

/-- The witness has all peaks centred at the origin. -/
def layer (h K L t : ℕ) (x : Axes h → UnitAddCircle) : ℝ :=
  ∑ u : Grid h K, atom (shape L t u) x

theorem layer_continuous (h K L t : ℕ) : Continuous (layer h K L t) :=
  continuous_finsetSum _ (fun _ _ => atom_continuous _)

theorem layer_nonneg (h K L t : ℕ) (x : Axes h → UnitAddCircle) :
    0 ≤ layer h K L t x := sum_nonneg (fun _ _ => atom_nonneg _ _)

theorem layer_zero (h K L t : ℕ) : layer h K L t 0 = ((K : ℝ) + 1) ^ h := by
  simp only [layer, atom_zero, sum_const, card_univ, grid_card, nsmul_eq_mul, mul_one]
  push_cast
  rfl

theorem layer_max (h K L t : ℕ) (x : Axes h → UnitAddCircle) :
    layer h K L t x ≤ layer h K L t 0 := by
  exact sum_le_sum fun u _ => (atom_le_one _ _).trans_eq (atom_zero _).symm

theorem layer_mem {N : ℕ} (hL : 2 * t * h * K ≤ L) (hN : 2 ^ L ≤ N) :
    (fun x => (layer h K L t x : ℂ)) ∈ crossSpace (Axes h) N := by
  have ha (u : Grid h K) : (fun x => (atom (shape L t u) x : ℂ)) ∈
      crossSpace (Axes h) N := by
    simpa only [add_zero] using atom_shift_mem (shape L t u) 0
      (N := N) (by rwa [shape_sum hL u])
  have hs := Submodule.sum_mem (crossSpace (Axes h) N) (t := univ) (fun u _ => ha u)
  convert hs using 1
  funext x
  simp only [layer, Complex.ofReal_sum, Finset.sum_apply]

private theorem tuple_integrable (L : ℕ) (u : Grid h K) (v : Fin t → Grid h K) :
    Integrable (fun x => atom (shape L t u) x * ∏ j, atom (shape L t (v j)) x)
      (torusMeasure (Axes h)) :=
  ((atom_continuous _).mul (continuous_finsetProd _ fun _ _ =>
    atom_continuous _)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Pairwise overlap suffices to control the full product because every
omitted peak lies in the interval [0,1]. -/
private theorem tuple_bound (ht : 1 ≤ t) (hL : 2 * t * h * K ≤ L)
    (u : Grid h K) (v : Fin t → Grid h K) :
    (∫ x, atom (shape L t u) x * ∏ j, atom (shape L t (v j)) x
      ∂torusMeasure (Axes h)) ≤ ((2 : ℝ) ^ L)⁻¹ * ∏ j, weight u (v j) := by
  obtain ⟨j, hj, hj'⟩ := exists_max_image univ (fun j => distance u (v j))
    ⟨⟨0, ht⟩, mem_univ _⟩
  have hsum : (∑ i, distance u (v i)) ≤ t * distance u (v j) := by
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ (fun i => distance u (v i)) (distance u (v j)) hj'
  have hexcess := (Nat.add_le_add_left hsum L).trans (shape_separation hL u (v j))
  have hi : Integrable (fun x => atom (shape L t u) x * atom (shape L t (v j)) x)
      (torusMeasure (Axes h)) :=
    ((atom_continuous _).mul (atom_continuous _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (integral_mono (tuple_integrable L u v) hi ?_).trans
    ((atom_overlap _ _).trans ?_)
  · intro x
    apply mul_le_mul_of_nonneg_left _ (atom_nonneg _ _)
    rw [← mul_prod_erase _ _ hj]
    exact mul_le_of_le_one_right (atom_nonneg _ _)
      (prod_le_one₀ (fun _ _ => atom_nonneg _ _) (fun _ _ => atom_le_one _ _))
  · unfold weight
    rw [prod_pow_eq_pow_sum, one_div, inv_pow, ← mul_inv, ← pow_add]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexcess)

private theorem fixed_anchor (ht : 1 ≤ t) (hL : 2 * t * h * K ≤ L)
    (u : Grid h K) :
    (∫ x, atom (shape L t u) x * layer h K L t x ^ t ∂torusMeasure (Axes h)) ≤
      ((2 : ℝ) ^ L)⁻¹ * (3 ^ h) ^ t := by
  have he (x : Axes h → UnitAddCircle) :
      atom (shape L t u) x * layer h K L t x ^ t =
        ∑ v : Fin t → Grid h K,
          atom (shape L t u) x * ∏ j, atom (shape L t (v j)) x := by
    have hexp := Fintype.prod_sum (κ := fun _ : Fin t => Grid h K)
      (fun _ v => atom (shape L t v) x)
    simp only [prod_const, card_univ, Fintype.card_fin] at hexp
    rw [layer, hexp, mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun v _ => tuple_integrable L u v)]
  refine (sum_le_sum (fun v _ => tuple_bound ht hL u v)).trans ?_
  rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin t => Grid h K)
    (fun _ v => weight u v), prod_const, card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold weight; positivity) (row u) t)
    (by positivity)

/-- Each of the t remaining choices costs a dimension-only geometric sum. -/
theorem integer_moment (ht : 1 ≤ t) (hL : 2 * t * h * K ≤ L) :
    (∫ x, layer h K L t x ^ (t + 1) ∂torusMeasure (Axes h)) ≤
      ((K : ℝ) + 1) ^ h * (((2 : ℝ) ^ L)⁻¹ * (3 ^ h) ^ t) := by
  have he (x) : layer h K L t x ^ (t + 1) =
      ∑ u : Grid h K, atom (shape L t u) x * layer h K L t x ^ t := by
    rw [pow_succ', ← sum_mul]
    rfl
  have hi (u : Grid h K) : Integrable
      (fun x => atom (shape L t u) x * layer h K L t x ^ t) (torusMeasure (Axes h)) :=
    ((atom_continuous _).mul ((layer_continuous h K L t).pow t)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine (sum_le_card_nsmul _ _ _ (fun u _ => fixed_anchor ht hL u)).trans_eq ?_
  rw [card_univ, grid_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

theorem first_moment (hL : 2 * t * h * K ≤ L) :
    (∫ x, layer h K L t x ∂torusMeasure (Axes h)) =
      ((K : ℝ) + 1) ^ h * ((2 : ℝ) ^ L)⁻¹ := by
  unfold layer
  have hi (u : Grid h K) : Integrable (atom (shape L t u)) (torusMeasure (Axes h)) :=
    (atom_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun u _ => hi u)]
  simp only [atom_mean, shape_sum hL, sum_const, card_univ, grid_card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Comparison with the first and (t+1)-st moments covers all intermediate
real orders, including q=1. -/
theorem real_moment (ht : 1 ≤ t) (hL : 2 * t * h * K ≤ L)
    {q : ℝ} (hq : 1 ≤ q) (hqt : q ≤ (t : ℝ)) :
    (∫ x, layer h K L t x ^ q ∂torusMeasure (Axes h)) ≤
      2 * ((K : ℝ) + 1) ^ h * ((2 : ℝ) ^ L)⁻¹ * (3 ^ h) ^ t := by
  let F := layer h K L t
  have hcmp (x) : F x ^ q ≤ F x + F x ^ (t + 1) := by
    have hn : 0 ≤ F x := layer_nonneg _ _ _ _ x
    rcases le_total (F x) 1 with h | h
    · exact (Real.rpow_le_self_of_le_one hn h hq).trans (le_add_of_nonneg_right (by positivity))
    · have hq' : q ≤ ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hh := Real.rpow_le_rpow_of_exponent_le h hq'
      rw [Real.rpow_natCast] at hh
      exact hh.trans (le_add_of_nonneg_left hn)
  have hc : Continuous F := layer_continuous _ _ _ _
  have hi : Integrable F (torusMeasure (Axes h)) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : Integrable (fun x => F x ^ (t + 1)) (torusMeasure (Axes h)) :=
    (hc.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hiq : Integrable (fun x => F x ^ q) (torusMeasure (Axes h)) :=
    (hc.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (integral_mono hiq (hi.add hi') hcmp).trans ?_
  rw [integral_add' hi hi']
  unfold F
  rw [first_moment hL]
  refine (add_le_add le_rfl (integer_moment ht hL)).trans ?_
  have h3 : 1 ≤ ((3 : ℝ) ^ h) ^ t := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ ((K : ℝ) + 1) ^ h * ((2 : ℝ) ^ L)⁻¹ by positivity)
  linarith only [hmul]

end HyperbolicCross.Moments
