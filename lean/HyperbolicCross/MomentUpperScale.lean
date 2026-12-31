import HyperbolicCross.Parameters

/-!
# Choosing the kernel scale for real moment orders

The integer s is the ceiling of q. Thus 2^(ds/q) costs at most 4^d and
the complementary exponent acts on the logarithmic factor.
-/

noncomputable section

namespace HyperbolicCross.Moments

def upperConstant (h : ℕ) (C : ℝ) : ℝ := C * 2 ^ h * 4 ^ (h + 1)

theorem upperConstant_pos (h : ℕ) {C : ℝ} (hC : 1 ≤ C) : 0 < upperConstant h C := by
  unfold upperConstant
  positivity

variable {N s d h : ℕ} {q C : ℝ}

private theorem log_scale (hN : 1 ≤ N) (hq : 1 ≤ q) (hqs : q ≤ (s : ℝ)) :
    1 + (Nat.log 2 N : ℝ) / s ≤ 2 * (1 + Real.log N / q) := by
  have hq' := zero_lt_one.trans_le hq
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hh : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
    have hu := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
    linarith
  have hu : (Nat.log 2 N : ℝ) / s ≤ 2 * Real.log N / q :=
    div_le_div₀ ((Nat.cast_nonneg _).trans hh) hh hq' hqs
  rw [mul_div_assoc] at hu
  linarith only [hu]

private theorem exponential_scale (hd : d ≤ h + 1) (hq : 1 ≤ q) (hs : (s : ℝ) ≤ 2 * q) :
    ((2 : ℝ) ^ (d * s)) ^ (1 / q) ≤ (4 : ℝ) ^ (h + 1) := by
  have hq' := zero_lt_one.trans_le hq
  have hr : (s : ℝ) * (1 / q) ≤ 2 := by
    rwa [← mul_div_assoc, mul_one, div_le_iff₀ hq']
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul, mul_assoc]
  calc
    _ ≤ (2 : ℝ) ^ ((d : ℝ) * 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr (by positivity))
    _ = (4 : ℝ) ^ d := by rw [Real.rpow_natCast_mul (by norm_num), Real.rpow_two, ← pow_mul,
      Nat.mul_comm, pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd

/-- Combining the two scales preserves the exact exponent h(1−1/q). -/
theorem kernel_scale (hC : 1 ≤ C) (hN : 1 ≤ N) (hq : 1 ≤ q) (hd : d ≤ h + 1)
    (hqs : q ≤ (s : ℝ)) (hs : (s : ℝ) ≤ 2 * q) :
    (C * (1 + (Nat.log 2 N : ℝ) / s) ^ h) ^ (1 - 1 / q) *
      (C * (N : ℝ) * 2 ^ (d * s)) ^ (1 / q) ≤
        upperConstant h C *
          ((N : ℝ) ^ (1 / q) * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q))) := by
  have hq' := zero_lt_one.trans_le hq
  have hv : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_iff₀ hq').mpr (by simpa))
  have hv' : 1 - 1 / q ≤ 1 := sub_le_self _ (by positivity)
  have hc := zero_lt_one.trans_le hC
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hl : ((1 + (Nat.log 2 N : ℝ) / s) ^ h) ^ (1 - 1 / q) ≤
      2 ^ h * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q)) := by
    have he := pow_le_pow_left₀ (by positivity) (log_scale hN hq hqs) h
    refine (Real.rpow_le_rpow (by positivity) he hv).trans ?_
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_natCast_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) hv') (by positivity)
  rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hc.le (by positivity)]
  have he : C ^ (1 - 1 / q) * C ^ (1 / q) = C := by
    rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ (C ^ (1 - 1 / q) * (2 ^ h * (1 + Real.log N / q) ^ ((h : ℝ) * (1 - 1 / q)))) *
        (C ^ (1 / q) * (N : ℝ) ^ (1 / q) * 4 ^ (h + 1)) := by
      have hh := exponential_scale hd hq hs
      gcongr
    _ = _ := by
      unfold upperConstant
      conv_rhs => lhs; lhs; lhs; rw [← he]
      ring

end HyperbolicCross.Moments
