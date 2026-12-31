import HyperbolicCross.EnergyFourier
import HyperbolicCross.Lower

/-!
# Counting the product cross

For the lower bound we use disjoint positive boxes in a layer of shapes.
For the upper bound we group the free coordinates by dyadic levels and
allow the last coordinate to use all the remaining bandwidth.
-/

open Finset

noncomputable section

namespace HyperbolicCross.Energy

variable {h N L K : ℕ}

/-- A single axis supplies at least N distinct frequencies. -/
theorem bandwidth_le_card (h N : ℕ) : N ≤ (spectrum (Axes h) N).card := by
  let k (n : ℕ) : Axes h → ℤ := fun i => Option.elim i (n : ℤ) (fun _ => 0)
  rw [← card_range N]
  refine card_le_card_of_injOn k ?_ ?_
  · intro n hn
    have hu := mem_range.mp hn
    rw [card_range, Finset.mem_coe, mem_spectrum, cost, Fintype.prod_option]
    simp only [k, Option.elim_none, Option.elim_some, Int.natAbs_natCast, Int.natAbs_zero,
      max_eq_left (show (0 : ℕ) ≤ 1 by decide), prod_const_one, mul_one]
    omega
  · intro n _ m _ he
    simpa only [k, Option.elim_none, Nat.cast_inj] using congrFun he none

private def interval (a : ℕ) : Finset ℤ :=
  Ioc (↑((2 ^ a : ℕ) / 2)) (↑(2 ^ a : ℕ))

private theorem interval_card (a : ℕ) : 2 ^ a ≤ 2 * (interval a).card := by
  rw [interval, Int.card_Ioc]
  omega

private theorem interval_mem {a : ℕ} {n : ℤ} (hn : n ∈ interval a) :
    max 1 n.natAbs ≤ 2 ^ a := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  omega

private theorem interval_disjoint {a b : ℕ} (hab : a < b) :
    Disjoint (interval a) (interval b) := by
  have hh : 2 ^ a * 2 ≤ 2 ^ b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hab
  refine disjoint_left.mpr fun n ha hb => ?_
  have hu := (mem_Ioc.mp ha).2
  have hl := (mem_Ioc.mp hb).1
  omega

private def box (L : ℕ) (u : Grid h K) : Finset (Axes h → ℤ) :=
  Fintype.piFinset (fun i => interval (shape L 1 u i))

private theorem box_card (hL : 2 * 1 * h * K ≤ L) (u : Grid h K) :
    2 ^ L ≤ 2 ^ (h + 1) * (box L u).card := by
  rw [box, Fintype.card_piFinset]
  have hc := prod_le_prod (s := univ) (fun i _ => interval_card (shape L 1 u i))
  rwa [prod_pow_eq_pow_sum, shape_sum hL, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_option, Fintype.card_fin] at hc

private theorem box_subset (hL : 2 * 1 * h * K ≤ L) (hN : 2 ^ L ≤ N) (u : Grid h K) :
    box L u ⊆ spectrum (Axes h) N := by
  intro k hk
  rw [mem_spectrum, cost]
  refine (prod_le_prod (fun i _ => interval_mem (Fintype.mem_piFinset.mp hk i))).trans ?_
  rwa [prod_pow_eq_pow_sum, shape_sum hL]

private theorem box_disjoint (L : ℕ) (u v : Grid h K) (hne : u ≠ v) :
    Disjoint (box L u) (box L v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine disjoint_left.mpr fun k hu hv => ?_
  have ha := Fintype.mem_piFinset.mp hu (some i)
  have hb := Fintype.mem_piFinset.mp hv (some i)
  have he : shape L 1 u (some i) ≠ shape L 1 v (some i) := by
    simp only [shape]
    omega
  rcases he.lt_or_gt with h | h
  · exact disjoint_left.mp (interval_disjoint h) ha hb
  · exact disjoint_left.mp (interval_disjoint h) hb ha

/-- All boxes in the spaced layer contribute separately. -/
theorem grid_card_lower (hL : 2 * 1 * h * K ≤ L) (hN : 2 ^ L ≤ N) :
    (K + 1) ^ h * 2 ^ L ≤ 2 ^ (h + 1) * (spectrum (Axes h) N).card := by
  let U := (univ : Finset (Grid h K)).biUnion (box L)
  have hs : U ⊆ spectrum (Axes h) N := by
    intro k hk
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hk
    exact box_subset hL hN u hu
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card hs))
  unfold U
  rw [card_biUnion (fun u _ v _ hne => box_disjoint L u v hne), mul_sum]
  have hh := sum_le_sum (s := univ) (fun u _ => box_card hL u)
  simpa only [sum_const, card_univ, grid_card, smul_eq_mul] using hh

private def freeLevels (k : Axes h → ℤ) (i : Fin h) : ℕ :=
  Nat.log 2 (max 1 (k (some i)).natAbs)

private def levelSet (h N : ℕ) : Finset (Fin h → ℕ) :=
  Fintype.piFinset (fun _ => range (Nat.log 2 N + 1))

private theorem levels_mem {k : Axes h → ℤ} (hk : k ∈ spectrum (Axes h) N) :
    freeLevels k ∈ levelSet h N := by
  refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)
  have hi : max 1 (k (some i)).natAbs ≤ cost k :=
    Finset.single_le_prod (fun j _ => le_max_left 1 (k j).natAbs) (mem_univ (some i))
  exact Nat.log_mono_right (hi.trans (mem_spectrum.mp hk))

private def width (N : ℕ) (a : Fin h → ℕ) : Axes h → ℕ
  | none => N / 2 ^ (∑ i, a i)
  | some i => 2 ^ a i

private def signedInterval (n : ℕ) : Finset ℤ :=
  Ico (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ)

private theorem signed_card (n : ℕ) : (signedInterval n).card = 4 * n := by
  rw [signedInterval, Int.card_Ico]
  omega

private theorem signed_mem {k : Axes h → ℤ} (hk : k ∈ spectrum (Axes h) N) (i : Axes h) :
    k i ∈ signedInterval (width N (freeLevels k) i) := by
  rw [signedInterval, mem_Ico]
  cases i with
  | none =>
    have hu := mem_spectrum.mp hk
    rw [cost, Fintype.prod_option] at hu
    have hh : 2 ^ (∑ i, freeLevels k i) ≤ ∏ i, max 1 (k (some i)).natAbs := by
      rw [← prod_pow_eq_pow_sum]
      exact prod_le_prod fun i _ => Nat.pow_log_le_self _ (by omega)
    have hw : max 1 (k none).natAbs ≤ width N (freeLevels k) none :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr ((Nat.mul_le_mul_left _ hh).trans hu)
    omega
  | some i =>
    have hh : (k (some i)).natAbs < 2 ^ (freeLevels k i + 1) :=
      (le_max_right 1 _).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    rw [pow_succ'] at hh
    simp only [width]
    omega

private theorem level_card (N : ℕ) (a : Fin h → ℕ) :
    ((spectrum (Axes h) N).filter (fun k => freeLevels k = a)).card ≤ 4 ^ (h + 1) * N := by
  let V := Fintype.piFinset (fun i => signedInterval (width N a i))
  have hs : ((spectrum (Axes h) N).filter (fun k => freeLevels k = a)) ⊆ V := by
    intro k hk
    obtain ⟨hm, he⟩ := mem_filter.mp hk
    exact Fintype.mem_piFinset.mpr fun i => by rw [← he]; exact signed_mem hm i
  refine (card_le_card hs).trans ?_
  unfold V
  rw [Fintype.card_piFinset]
  simp only [signed_card, prod_mul_distrib, prod_const, card_univ, Axes,
    Fintype.card_option, Fintype.card_fin]
  apply Nat.mul_le_mul_left
  rw [Fintype.prod_option]
  simp only [width, prod_pow_eq_pow_sum]
  exact Nat.div_mul_le_self _ _

/-- At fixed free levels the signed box has O_d(N) points. -/
theorem grid_card_upper (h N : ℕ) :
    (spectrum (Axes h) N).card ≤ (Nat.log 2 N + 1) ^ h * (4 ^ (h + 1) * N) := by
  have he := sum_fiberwise_of_maps_to (s := spectrum (Axes h) N) (t := levelSet h N)
    (g := freeLevels) (fun _ hk => levels_mem hk) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at he
  rw [← he]
  refine (sum_le_card_nsmul _ _ _ (fun a _ => level_card N a)).trans_eq ?_
  simp only [levelSet, Fintype.card_piFinset, card_range, prod_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

end HyperbolicCross.Energy
