import HyperbolicCross.Atoms

/-!
# A smooth reproducer and its annular variant

The dyadic identity for normalized peaks makes the absolute kernel estimate
telescope at every point. It also compares densities at different scales.
-/

open MeasureTheory AddCircle Finset

noncomputable section
namespace HyperbolicCross.Kernel

theorem unit_mode (k : ℤ) (x : UnitAddCircle) : ‖fourier k x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem dyadic_sum (a : ℕ) (x : UnitAddCircle) :
    (∑ j : Fin (2^(a+1)), fourier (j.val : ℤ) x) =
      (1 + fourier ((2:ℕ)^a : ℤ) x) * ∑ j : Fin (2^a), fourier (j.val : ℤ) x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => fourier (j : ℤ) x),
    Fin.sum_univ_eq_sum_range (fun j => fourier (j : ℤ) x), pow_succ, Nat.mul_two,
    sum_range_add, add_mul, one_mul, mul_sum]
  simp only [Nat.cast_add, fourier_add, Nat.cast_pow]

/-- At each doubling, the lost mass at a point is a squared difference. -/
theorem dyadic_drop (a : ℕ) (x : UnitAddCircle) :
    peak a x * ‖1 - fourier ((2:ℕ)^a : ℤ) x‖^2 = 4 * (peak a x - peak (a+1) x) := by
  have ht := parallelogram_law_with_norm ℂ (1:ℂ) (fourier ((2:ℕ)^a : ℤ) x)
  rw [norm_one, unit_mode] at ht
  have hh : peak (a+1) x = peak a x * ‖1 + fourier ((2:ℕ)^a : ℤ) x‖^2 / 4 := by
    unfold peak
    rw [dyadic_sum, norm_mul, pow_succ (2:ℝ) a]
    field_simp
    ring
  rw [hh]
  linear_combination peak a x * ht

theorem peak_anti (x : UnitAddCircle) : Antitone (fun a => peak a x) := by
  apply antitone_nat_of_succ_le
  intro a
  change peak (a+1) x ≤ peak a x
  have hh := mul_nonneg (peak_nonneg a x) (sq_nonneg ‖1 - fourier ((2:ℕ)^a : ℤ) x‖)
  rw [dyadic_drop] at hh
  linarith

theorem difference_multiple (k : ℤ) (x : UnitAddCircle) (n : ℕ) :
    ‖1 - fourier ((n:ℤ)*k) x‖ ≤ n * ‖1 - fourier k x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, fourier_add, Nat.cast_succ, add_mul, one_mul]
    rw [show 1 - fourier ((n:ℤ)*k) x * fourier k x =
      (1 - fourier ((n:ℤ)*k) x) + fourier ((n:ℤ)*k) x * (1 - fourier k x) by ring]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    rw [norm_mul, unit_mode, one_mul]

def arc (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)

theorem mem_arc {m : ℕ} {k : ℤ} : k ∈ arc m ↔ k.natAbs ≤ m := by
  rw [arc, Finset.mem_Icc]
  omega

theorem card_arc (m : ℕ) : (arc m).card = 2*m+1 := by
  rw [arc, Int.card_Icc]
  omega

def smooth (a : ℕ) (x : UnitAddCircle) : ℂ :=
  (∑ k ∈ arc (5*2^a), fourier k x) * (peak a x : ℂ)^4

def window (w : Bool) (a : ℕ) (x : UnitAddCircle) : ℂ :=
  if w then (1 - fourier (16 * ((2:ℕ)^a : ℤ)) x)^2 * smooth a x else smooth a x

theorem window_continuous (w : Bool) (a : ℕ) : Continuous (window w a) := by
  have hc := peak_continuous a
  unfold window smooth
  cases w <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

theorem smooth_bound (a : ℕ) (x : UnitAddCircle) :
    ‖smooth a x‖ ≤ 11 * 2^a * peak a x ^ 4 := by
  have h : ‖∑ k ∈ arc (5*2^a), fourier k x‖ ≤ 11*(2:ℝ)^a := by
    refine (norm_sum_le _ _).trans ?_
    simp only [unit_mode, sum_const, nsmul_eq_mul, mul_one, card_arc]
    push_cast
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := a)]
  rw [smooth, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (peak_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem window_bound (w : Bool) (a : ℕ) (x : UnitAddCircle) :
    ‖window w a x‖ ≤ 44 * 2^a * peak a x ^ 4 := by
  unfold window
  split
  · rw [norm_mul, norm_pow]
    have hn : ‖1 - fourier (16 * ((2:ℕ)^a : ℤ)) x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one, unit_mode]; norm_num)
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn 2) (smooth_bound a x)
      (norm_nonneg _) (by norm_num)).trans_eq ?_
    ring
  · exact (smooth_bound a x).trans (by gcongr; norm_num)

theorem window_drop (a : ℕ) (x : UnitAddCircle) :
    ‖window true a x‖ ≤ 11264 * 2^a * (peak a x - peak (a+1) x) := by
  have hn := difference_multiple ((2:ℕ)^a : ℤ) x 16
  norm_num only [Nat.cast_ofNat] at hn
  have h := peak_nonneg a x
  have hp : peak a x ^ 4 ≤ peak a x :=
    pow_le_of_le_one h (peak_le_one a x) (by decide)
  simp only [window, ↓reduceIte, norm_mul, norm_pow]
  calc
    _ ≤ (16 * ‖1 - fourier ((2:ℕ)^a : ℤ) x‖)^2 * (11 * 2^a * peak a x) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn 2)
        ((smooth_bound _ _).trans (mul_le_mul_of_nonneg_left hp (by positivity)))
        (norm_nonneg _) (by positivity)
    _ = 2816 * 2^a * (peak a x * ‖1 - fourier ((2:ℕ)^a : ℤ) x‖^2) := by ring
    _ = _ := by rw [dyadic_drop]; ring

theorem window_sum {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (x : UnitAddCircle) :
    ∑ j ∈ range n, ‖window true (s*j) x‖ / 2^(s*j) ≤ 11264 := by
  calc
    _ ≤ ∑ j ∈ range n, 11264 * (peak (s*j) x - peak (s*(j+1)) x) := by
      refine sum_le_sum fun j _ => (div_le_iff₀ (by positivity)).mpr ?_
      apply (window_drop (s*j) x).trans
      rw [mul_right_comm (11264:ℝ)]
      have hp : peak (s*(j+1)) x ≤ peak (s*j+1) x :=
        peak_anti x (by rw [Nat.mul_succ]; omega)
      gcongr
    _ = 11264 * (peak 0 x - peak (s*n) x) := by
      rw [← mul_sum, sum_range_sub' (fun j => peak (s*j) x), Nat.mul_zero]
    _ ≤ _ := by linarith [peak_le_one 0 x, peak_nonneg (s*n) x]

theorem window_integral (w : Bool) (a : ℕ) :
    (∫ x, ‖window w a x‖ ∂haarAddCircle) ≤ 44 := by
  have h : Continuous (fun x => 44 * (2:ℝ)^a * peak a x) :=
    continuous_const.mul (peak_continuous _)
  calc
    _ ≤ ∫ x, 44 * (2:ℝ)^a * peak a x ∂haarAddCircle := by
      refine integral_mono ((window_continuous _ _).norm.integrable_of_hasCompactSupport
        (.of_compactSpace _)) (h.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro x
      exact (window_bound _ _ x).trans (mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (peak_nonneg _ _) (peak_le_one _ _) (by decide)) (by positivity))
    _ = _ := by rw [integral_const_mul, peak_mean]; field_simp

end HyperbolicCross.Kernel

