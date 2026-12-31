import HyperbolicCross.FourthDefs

/-!
# Multiplicities of sums from dyadic frequency bands

For a fixed output frequency, one input coordinate determines the other.
Retaining the smaller scale in each coordinate gives a product bound that
decays geometrically in the distance between the two level vectors.
-/

open Finset
noncomputable section
namespace HyperbolicCross.Energy

variable {d N : ℕ} {a b : Fin d → ℕ} {k : Fin d → ℤ}

/-- The lower endpoint in each dyadic interval bounds the product of scales. -/
lemma band_level_power (hk : k ∈ band N a) : 2^(∑ i, a i) ≤ N := by
  obtain ⟨hs, rfl⟩ := mem_filter.mp hk
  refine le_trans ?_ (mem_spectrum.mp hs)
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun i _ => Nat.pow_log_le_self 2
    (show max 1 (k i).natAbs ≠ 0 by omega))

/-- A signed dyadic coordinate lies in an interval of length four times
the scale, also at level zero. -/
lemma band_level_interval (hk : k ∈ band N a) (i : Fin d) :
    k i ∈ Ico (-((2^(a i+1):ℕ):ℤ)) ((2^(a i+1):ℕ):ℤ) := by
  obtain ⟨_, rfl⟩ := mem_filter.mp hk
  have hh : (k i).natAbs < 2^(levels k i+1) :=
    lt_of_le_of_lt (le_max_right 1 _) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  rw [mem_Ico]
  omega

/-- Inject each pair with sum `u` into a box, choosing the input of smaller
dyadic scale separately in every coordinate. -/
lemma pair_count_box (N : ℕ) (a b : Fin d → ℕ) (u : Fin d → ℤ) :
    (multiplied (band N a) (band N b) u).card ≤ 4^d * 2^(∑ i, min (a i) (b i)) := by
  let width (i : Fin d) : ℕ := 2^(min (a i) (b i)+1)
  let box (i : Fin d) := Ico (-(width i:ℤ)) (width i:ℤ)
  let keep (p : (Fin d → ℤ) × (Fin d → ℤ)) (i : Fin d) :=
    if a i ≤ b i then p.1 i else p.2 i
  have hcard (i : Fin d) : (box i).card = 4 * 2^min (a i) (b i) := by
    unfold box
    rw [Int.card_Ico, sub_neg_eq_add, ← Nat.cast_add, Int.toNat_natCast]
    unfold width
    rw [pow_succ]
    ring
  calc
    _ ≤ (Fintype.piFinset box).card := by
      refine card_le_card_of_injOn keep ?_ ?_
      · intro p hp
        obtain ⟨hpa, hpb⟩ := mem_product.mp (mem_filter.mp hp).1
        refine Fintype.mem_piFinset.mpr fun i => ?_
        unfold keep box width
        by_cases h : a i ≤ b i
        · rw [ite_eq_left h, min_eq_left h]
          exact band_level_interval hpa i
        · rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]
          exact band_level_interval hpb i
      · intro p hp q hq he
        have hsum : p.1 + p.2 = q.1 + q.2 :=
          (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        have heq (i : Fin d) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
          have hs := congrFun hsum i
          simp only [Pi.add_apply] at hs
          have hk := congrFun he i
          unfold keep at hk
          split at hk <;> omega
        exact Prod.ext (funext fun i => (heq i).1) (funext fun i => (heq i).2)
    _ = _ := by
      rw [Fintype.card_piFinset]
      simp only [hcard, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_pow_eq_pow_sum]

/-- The gap accounts exactly for the difference between twice the retained
level sum and the combined level sums. -/
lemma min_level_power (ha : 2^(∑ i, a i) ≤ N) (hb : 2^(∑ i, b i) ≤ N) :
    (2:ℝ)^(∑ i, min (a i) (b i)) ≤ (N:ℝ) * (ratio ^ Packing.gap a b)^2 := by
  have he : 2 * (∑ i, min (a i) (b i)) + Packing.gap a b = (∑ i, a i) + ∑ i, b i := by
    unfold Packing.gap
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold levelGap
    omega
  have hr : (ratio ^ Packing.gap a b)^2 = ((Real.sqrt 2) ^ Packing.gap a b)⁻¹ := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ratio, Real.sq_sqrt (by positivity), one_div, inv_pow]
  rw [hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
  calc
    _ = (2:ℝ)^((∑ i, a i) + ∑ i, b i) := by
      rw [← he, pow_add, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (Packing.gap a b),
        pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
      rw [Nat.mul_comm (∑ i, min (a i) (b i)) 2]
    _ ≤ _ := by
      rw [pow_add, sq]
      exact_mod_cast Nat.mul_le_mul ha hb

/-- Uniform number of pairs of frequencies in two bands with prescribed sum. -/
theorem pair_count (N : ℕ) (a b : Fin d → ℕ) (u : Fin d → ℤ) :
    ((multiplied (band N a) (band N b) u).card : ℝ) ≤
      (4:ℝ)^d * N * (ratio ^ Packing.gap a b)^2 := by
  by_cases h : (multiplied (band N a) (band N b) u).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨hpa,hpb⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (min_level_power (band_level_power hpa) (band_level_power hpb))
      (show 0 ≤ (4:ℝ)^d by positivity))
    exact_mod_cast pair_count_box N a b u
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

end HyperbolicCross.Energy
