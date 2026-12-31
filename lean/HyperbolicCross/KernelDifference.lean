import HyperbolicCross.KernelSymbol

/-!
# One-dimensional differences at stride s

The initial difference is the level zero window itself. The same convention
is used for the real-valued Fourier coefficients.
-/

open MeasureTheory AddCircle Finset

noncomputable section
namespace HyperbolicCross.Kernel

def inc {G : Type} [AddGroup G] (f : ℕ → G) : ℕ → G
  | 0 => f 0
  | j+1 => f (j+1) - f j

theorem inc_sum {G : Type} [AddCommGroup G] (f : ℕ → G) (n : ℕ) :
    ∑ j ∈ range (n+1), inc f j = f n := by
  induction n with
  | zero => simp [inc]
  | succ n ih => rw [sum_range_succ, ih, inc]; abel

def layer (w : Bool) (s j : ℕ) (x : UnitAddCircle) : ℂ :=
  inc (fun t => window w (s*t) x) j

def levelSym (w : Bool) (s j : ℕ) (k : ℤ) : ℝ :=
  inc (fun t => symbol w (s*t) k) j

theorem layer_continuous (w : Bool) (s j : ℕ) : Continuous (layer w s j) := by
  cases j with
  | zero => exact window_continuous w (s*0)
  | succ j => exact (window_continuous _ _).sub (window_continuous _ _)

theorem layer_integral (w : Bool) (s j : ℕ) :
    (∫ x, ‖layer w s j x‖ ∂haarAddCircle) ≤ 88 := by
  cases j with
  | zero => exact (window_integral w (s*0)).trans (by norm_num)
  | succ j =>
    have hi (a : ℕ) : Integrable (fun x => ‖window w a x‖) haarAddCircle :=
      (window_continuous _ _).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hl := (layer_continuous w s (j+1)).norm.integrable_of_hasCompactSupport
      (μ := (haarAddCircle : Measure UnitAddCircle)) (.of_compactSpace _)
    apply (integral_mono hl ((hi (s*(j+1))).add (hi (s*j))) (fun x => norm_sub_le _ _)).trans
    simp only [Pi.add_apply, integral_add (hi _) (hi _)]
    linarith [window_integral w (s*(j+1)), window_integral w (s*j)]

theorem layer_bound (w : Bool) (s j : ℕ) (x : UnitAddCircle) :
    ‖layer w s j x‖ ≤ 88 * 2^(s*j) * peak (s*(j-1)) x ^ 4 := by
  cases j with
  | zero => exact (window_bound w (s*0) x).trans (by simp; gcongr; norm_num)
  | succ j =>
    have h : s*j ≤ s*(j+1) := by gcongr; omega
    have hp : peak (s*(j+1)) x ≤ peak (s*j) x := peak_anti x h
    have h0 := peak_nonneg (s*(j+1)) x
    simp only [Nat.succ_sub_one, layer, inc]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (window_bound _ _ _) (window_bound _ _ _)).trans
    rw [show (88:ℝ) = 44+44 by norm_num, add_mul, add_mul]
    exact add_le_add (by gcongr) (by gcongr; norm_num)


theorem layer_sum {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (x : UnitAddCircle) :
    ∑ j ∈ range (n+1), ‖layer true s j x‖ / 2^(s*j) ≤ 22528 := by
  let v (j : ℕ) := ‖window true (s*j) x‖ / 2^(s*j)
  suffices hh : ∑ j ∈ range (n+1), ‖layer true s j x‖ / 2^(s*j) ≤
      (∑ j ∈ range (n+1), v j) + ∑ j ∈ range n, v j by
    exact hh.trans ((add_le_add (window_sum hs _ _) (window_sum hs _ _)).trans (by norm_num))
  rw [sum_range_succ', sum_range_succ' v, add_right_comm, ← sum_add_distrib]
  refine add_le_add (sum_le_sum fun j _ => ?_) le_rfl
  change ‖window true (s*(j+1)) x - window true (s*j) x‖ / _ ≤ _
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
  rw [add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by gcongr; omega)))

theorem level_expansion (w : Bool) {s j r : ℕ} (hr : 41 * 2^(s*j) ≤ r)
    (x : UnitAddCircle) :
    ∑ k ∈ arc r, (levelSym w s j k : ℂ) * fourier k x = layer w s j x := by
  cases j with
  | zero => exact symbol_expansion w hr x
  | succ j =>
    have ht : 41 * 2^(s*j) ≤ r := le_trans (by gcongr; omega) hr
    simp only [levelSym, inc, layer, Complex.ofReal_sub, sub_mul, sum_sub_distrib,
      symbol_expansion w hr, symbol_expansion w ht]

theorem level_low (w : Bool) {s j : ℕ} {k : ℤ} (hj : 0 < j) (h : k.natAbs ≤ 2^(s*(j-1))) :
    levelSym w s j k = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.succ_sub_one] at h
    have h' : k.natAbs ≤ 2^(s*(j+1)) := h.trans (by gcongr; omega)
    simp only [levelSym, inc, symbol_low _ h', symbol_low _ h, sub_self]

theorem level_high (w : Bool) {s j : ℕ} {k : ℤ} (h : 41 * 2^(s*j) < k.natAbs) :
    levelSym w s j k = 0 := by
  cases j with
  | zero => exact symbol_high w h
  | succ j =>
    have h' : 41 * 2^(s*j) < k.natAbs := lt_of_le_of_lt (by gcongr; omega) h
    simp only [levelSym, inc, symbol_high _ h, symbol_high _ h', sub_zero]

theorem level_nonneg (j : ℕ) (k : ℤ) : 0 ≤ levelSym false 4 j k := by
  cases j with
  | zero => exact (base_range 0 k).1
  | succ j =>
    apply sub_nonneg.mpr
    change baseSymbol (4*j) k ≤ baseSymbol (4*(j+1)) k
    by_cases h : k.natAbs ≤ 2^(4*(j+1))
    · rw [base_low h]
      exact (base_range _ _).2
    · rw [Nat.mul_succ, pow_add] at h
      rw [base_high (k := k) (by norm_num at h; omega)]
      exact (base_range _ _).1

end HyperbolicCross.Kernel
