import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Choose the integer depth and radix for the sparse-grid upper bound. The depth
is fixed independently of the bandwidth. The ceiling used to obtain an integer
radix contributes only a constant factor to the sample count.
-/

open Filter

namespace HyperbolicCross

/-- Rounding the `P`th root upwards covers the target bandwidth. At a fixed depth,
the resulting count grows at most as a constant times `N^(1+h/P)`. -/
lemma upper_radix {h P N : ℕ} (hP : 0 < (P:ℝ)) (hN : 2 ≤ N) :
    let b := ⌈(N:ℝ)^((P:ℝ)⁻¹)⌉₊
    2 ≤ b ∧ N ≤ b^P ∧
      ((4*(8*(P+1))^h * b^(P+h) : ℕ) : ℝ) ≤
        (4*(8*((P:ℝ)+1))^h * 2^(P+h)) * (N:ℝ)^(1+(h:ℝ)/P) := by
  intro b
  let x := (N:ℝ)^((P:ℝ)⁻¹)
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 ≤ (N:ℝ) := by positivity
  have hx : 1 < x := Real.one_lt_rpow hn (by positivity)
  have hx0 : 0 ≤ x := by linarith
  have hxb : x ≤ (b:ℝ) := Nat.le_ceil x
  have hbx : (b:ℝ) ≤ 2*x := by
    have hu : (b:ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hb : 1 < b := by exact_mod_cast (hx.trans_le hxb)
    omega
  · have hpow : x^P = (N:ℝ) := by
      unfold x
      rw [← Real.rpow_mul_natCast hn0, inv_mul_cancel₀ hP.ne', Real.rpow_one]
    have hbound := pow_le_pow_left₀ hx0 hxb P
    rw [hpow] at hbound
    exact_mod_cast hbound
  · have hpow : x^(P+h) = (N:ℝ)^(1+(h:ℝ)/P) := by
      unfold x
      rw [← Real.rpow_mul_natCast hn0, Nat.cast_add, mul_add, inv_mul_cancel₀ hP.ne',
        div_eq_mul_inv, mul_comm (P:ℝ)⁻¹]
    push_cast
    calc
      4*(8*((P:ℝ)+1))^h * (b:ℝ)^(P+h) ≤ 4*(8*((P:ℝ)+1))^h * (2*x)^(P+h) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbx _) (by positivity)
      _ = _ := by rw [mul_pow 2 x, hpow, ← mul_assoc]

/-- Reserving half of the excess exponent absorbs the radix rounding. -/
lemma upper_depth {h : ℕ} {η : ℝ} (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    let P := ⌈2*(h:ℝ)/η⌉₊
    0 < (P:ℝ) ∧ (h:ℝ)/P ≤ η/2 ∧
      3*(6*((P:ℝ)+1))^h ≤ 3*(12*((h:ℝ)+1))^h*(η⁻¹)^h := by
  intro P
  have hp : 0 < 2*(h:ℝ)/η := by positivity
  have hl : 2*(h:ℝ)/η ≤ (P:ℝ) := Nat.le_ceil _
  have hu : (P:ℝ) < 2*(h:ℝ)/η + 1 := Nat.ceil_lt_add_one hp.le
  have hP := hp.trans_le hl
  refine ⟨hP, ?_, ?_⟩
  · rw [div_le_iff₀ hP]
    linarith only [(div_le_iff₀ hη).mp hl]
  · have hs : 6*((P:ℝ)+1) ≤ 12*((h:ℝ)+1)*η⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hη]
      have hmul := (lt_div_iff₀ hη).mp (sub_lt_iff_lt_add.mpr hu)
      linarith only [hmul, hη1]
    rw [mul_assoc 3 ((12*((h:ℝ)+1))^h), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)

/-- A fixed depth and a bandwidth-dependent radix attain the prescribed sample
budget for all sufficiently large bandwidths, with explicit dependence on `η`. -/
theorem upper_parameters {h : ℕ} {η : ℝ} (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∃ b P : ℕ, 2 ≤ b ∧ N ≤ b^P ∧
      ((4*(8*(P+1))^h * b^(P+h) : ℕ) : ℝ) ≤ (N:ℝ)^(1+η) ∧
      3*(6*((P:ℝ)+1))^h ≤ 3*(12*((h:ℝ)+1))^h*(η⁻¹)^h := by
  let P := ⌈2*(h:ℝ)/η⌉₊
  let C := 4*(8*((P:ℝ)+1))^h * 2^(P+h)
  obtain ⟨hP, hfrac, hbound⟩ := upper_depth hh hη hη1
  have hc : ∀ᶠ N : ℕ in atTop, C ≤ (N:ℝ)^(η/2) :=
    ((tendsto_rpow_atTop (show 0 < η/2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop 2, hc] with N hN hcost
  obtain ⟨hb, hcover, hcount⟩ := upper_radix (h := h) hP hN
  refine ⟨⌈(N:ℝ)^((P:ℝ)⁻¹)⌉₊, P, hb, hcover, hcount.trans ?_, hbound⟩
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  calc
    C * (N:ℝ)^(1+(h:ℝ)/P) ≤ (N:ℝ)^(η/2) * (N:ℝ)^(1+η/2) :=
      mul_le_mul hcost (Real.rpow_le_rpow_of_exponent_le hn
        (add_le_add_right hfrac 1)) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (show 0 < (N:ℝ) by positivity)]
      ring_nf

end HyperbolicCross
