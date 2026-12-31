import HyperbolicCross.Parameters

/-!
# Uniform scale of the moment witness

Choose the full available dyadic bandwidth L and use spacing twice the
ceiling of q. The cube can have side length one, which also covers large q.
-/

noncomputable section

namespace HyperbolicCross.Moments

def gridFactor (h : ℕ) : ℝ := 2 + 4 * ((h : ℝ) + 1)

def lowerConstant (h : ℕ) : ℝ := 4 * (3 ^ h) ^ 2 * gridFactor h ^ h

theorem gridFactor_one (h : ℕ) : 1 ≤ gridFactor h := by
  unfold gridFactor
  linarith [Nat.cast_nonneg (α := ℝ) h]

theorem lowerConstant_pos (h : ℕ) : 0 < lowerConstant h := by
  unfold lowerConstant gridFactor
  positivity

variable {h N L K t : ℕ} {q : ℝ}

/-- No reserve in the bandwidth is necessary for the unsquared peaks. -/
theorem dyadic_level (hN : 1 ≤ N) :
    let L := Nat.log 2 N
    2 ^ L ≤ N ∧ (N : ℝ) ≤ 2 * (2 : ℝ) ^ L ∧ Real.log N ≤ (L : ℝ) + 1 := by
  intro L
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hu : (N : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  refine ⟨Nat.pow_log_le_self _ (Nat.ne_of_gt hN), ?_, ?_⟩
  · rwa [pow_succ'] at hu
  · have hh := Real.log_le_log hn hu
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

/-- The selected grid retains a fraction depending only on dimension of
the side length 1+log(N)/q. -/
theorem grid_parameters (h : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    let L := Nat.log 2 N
    let t := ⌈q⌉₊
    let K := L / (2 * t * (h + 1))
    1 ≤ t ∧ q ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * q ∧ 2 * t * h * K ≤ L ∧
      1 + Real.log N / q ≤ gridFactor h * ((K : ℝ) + 1) := by
  intro L t K
  have hq' := zero_lt_one.trans_le hq
  have hqt : q ≤ t := Nat.le_ceil q
  have ht : 1 ≤ t := by exact_mod_cast hq.trans hqt
  have htq : (t : ℝ) ≤ 2 * q := by
    have hu : (t : ℝ) < q + 1 := Nat.ceil_lt_add_one hq'.le
    linarith
  refine ⟨ht, hqt, htq, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right K
      (Nat.mul_le_mul_left (2 * t) (Nat.le_succ h))).trans (Nat.mul_div_le _ _)
  have hl : (L : ℝ) ≤ 2 * (t : ℝ) * (h + 1 : ℝ) * ((K : ℝ) + 1) := by
    have hu : L < 2 * t * (h + 1) * (K + 1) :=
      Nat.lt_mul_div_succ L (by positivity)
    exact_mod_cast hu.le
  have hc : Real.log N / q ≤ 4 * ((h : ℝ) + 1) * ((K : ℝ) + 1) + 1 := by
    rw [div_le_iff₀ hq']
    calc
      _ ≤ (L : ℝ) + 1 := (dyadic_level hN).2.2
      _ ≤ 2 * (2 * q) * (h + 1 : ℝ) * ((K : ℝ) + 1) + q := by
        exact add_le_add (hl.trans (by gcongr)) hq
      _ = _ := by ring
  unfold gridFactor
  linarith only [hc, Nat.cast_nonneg (α := ℝ) K]

/-- Take the q-th root of the integral estimate. The ratio t/q costs no
more than two powers of the geometric row bound. -/
private theorem norm_scale {I D : ℝ} (hI : 0 ≤ I) (hD : 0 < D)
    (hu : (N : ℝ) ≤ 2 * (2 : ℝ) ^ L) (hq : 1 ≤ q) (ht : (t : ℝ) ≤ 2 * q)
    (hm : I ≤ 2 * D * ((2 : ℝ) ^ L)⁻¹ * (3 ^ h) ^ t) :
    (N : ℝ) ^ (1 / q) * I ^ (1 / q) ≤ 4 * (3 ^ h) ^ 2 * D ^ (1 / q) := by
  have hq' := zero_lt_one.trans_le hq
  have hq₁ : 1 / q ≤ 1 := (div_le_iff₀ hq').mpr (by simpa)
  have htq : (t : ℝ) * (1 / q) ≤ 2 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hq']
    exact ht
  have hh : (N : ℝ) * I ≤ 4 * (3 ^ h) ^ t * D := calc
    _ ≤ (2 * (2 : ℝ) ^ L) * (2 * D * ((2 : ℝ) ^ L)⁻¹ * (3 ^ h) ^ t) :=
      mul_le_mul hu hm hI (by positivity)
    _ = _ := by field_simp; ring
  rw [← Real.mul_rpow (by positivity) hI]
  refine (Real.rpow_le_rpow (by positivity) hh (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) hD.le,
    Real.mul_rpow (by positivity : 0 ≤ (4 : ℝ)) (by positivity),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (3 : ℝ) ^ h)]
  have h₃ : ((3 : ℝ) ^ h) ^ ((t : ℝ) * (1 / q)) ≤ ((3 : ℝ) ^ h) ^ 2 := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := h)) htq
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) hq₁)
      h₃ (by positivity) (by norm_num)) (by positivity)

/-- The powers of the grid size recombine to give its peak, uniformly in q. -/
theorem moment_scale {I : ℝ} (hI : 0 ≤ I) (hN : 1 ≤ N)
    (hu : (N : ℝ) ≤ 2 * (2 : ℝ) ^ L) (hq : 1 ≤ q) (ht : (t : ℝ) ≤ 2 * q)
    (hs : 1 + Real.log N / q ≤ gridFactor h * ((K : ℝ) + 1))
    (hm : I ≤ 2 * ((K : ℝ) + 1) ^ h * ((2 : ℝ) ^ L)⁻¹ * (3 ^ h) ^ t) :
    (N : ℝ) ^ (1 / q) * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q)) * I ^ (1 / q) ≤
      lowerConstant h * ((K : ℝ) + 1) ^ h := by
  let D := ((K : ℝ) + 1) ^ h
  have hD : 0 < D := by unfold D; positivity
  have hq' := zero_lt_one.trans_le hq
  have hu₀ : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_iff₀ hq').mpr (by simpa))
  have hu₁ : 1 - 1 / q ≤ 1 := sub_le_self _ (by positivity)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have ha := gridFactor_one h
  have ha' := zero_lt_one.trans_le ha
  have hside : (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q)) ≤
      gridFactor h ^ h * D ^ (1 - 1 / q) := by
    rw [Real.rpow_natCast_mul (by positivity)]
    have hpow : (1 + Real.log N / q) ^ h ≤ gridFactor h ^ h * D := by
      unfold D
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hs h
    refine (Real.rpow_le_rpow (by positivity) hpow hu₀).trans ?_
    rw [Real.mul_rpow (by positivity) hD.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (one_le_pow₀ ha) hu₁)
      (by positivity)
  have hn := norm_scale hI hD hu hq ht hm
  rw [mul_right_comm]
  refine (mul_le_mul hn hside (by positivity) (by positivity)).trans_eq ?_
  unfold lowerConstant
  change _ = _ * D
  rw [mul_mul_mul_comm, ← Real.rpow_add hD, add_sub_cancel, Real.rpow_one]

end HyperbolicCross.Moments
