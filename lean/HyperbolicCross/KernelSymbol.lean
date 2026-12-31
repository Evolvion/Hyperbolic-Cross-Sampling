import HyperbolicCross.KernelScale

/-!
# Multipliers of the small and large scale kernels

The fourth power of the normalized peak is a probability mixture of
characters. This makes the flat part, sign and cutoff explicit.
-/

open MeasureTheory AddCircle Finset

noncomputable section
namespace HyperbolicCross.Kernel

abbrev Terms (a : ℕ) := Fin 4 → PeakPair a

def mode (a : ℕ) (u : Terms a) : ℤ := ∑ i, peakMode a (u i)

def weight (a : ℕ) : ℝ := (((2:ℝ)^a)^2)⁻¹ ^ 4

theorem mode_bound (a : ℕ) (u : Terms a) : (mode a u).natAbs ≤ 4 * 2^a := by
  apply (Int.natAbs_sum_le _ _).trans
  have hh (i : Fin 4) : (peakMode a (u i)).natAbs ≤ 2^a :=
    (le_max_right _ _).trans (peak_mode_bound a _)
  simpa using sum_le_sum (s := univ) (fun i _ => hh i)

theorem weight_sum (a : ℕ) : ∑ _ : Terms a, weight a = 1 := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, nsmul_eq_mul]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, weight]
  field_simp

theorem fourier_sum {ι : Type} (s : Finset ι) (m : ι → ℤ) (x : UnitAddCircle) :
    fourier (∑ i ∈ s, m i) x = ∏ i ∈ s, fourier (m i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, fourier_add, ih]

theorem fourth_expansion (a : ℕ) (x : UnitAddCircle) :
    (peak a x : ℂ)^4 = ∑ u : Terms a, (weight a : ℂ) * fourier (mode a u) x := by
  have hp := peak_shift_expansion a x 0
  rw [add_zero] at hp
  have h := Fintype.prod_sum (κ := fun _ : Fin 4 => PeakPair a)
    (fun _ i => shiftCoeff a 0 i * fourier (peakMode a i) x)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [hp, h]
  refine sum_congr rfl fun u _ => ?_
  simp only [prod_mul_distrib, mode, fourier_sum, weight, shiftCoeff, fourier_eval_zero,
    one_div, prod_const, card_univ, Fintype.card_fin, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

def baseSymbol (a : ℕ) (k : ℤ) : ℝ :=
  ∑ u : Terms a, if (k - mode a u).natAbs ≤ 5*2^a then weight a else 0

theorem base_range (a : ℕ) (k : ℤ) : baseSymbol a k ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold baseSymbol weight
    exact sum_nonneg fun u _ => by split <;> positivity
  · rw [← weight_sum a]
    exact sum_le_sum fun u _ => by split <;> unfold weight <;> first | exact le_rfl | positivity

theorem base_low {a : ℕ} {k : ℤ} (h : k.natAbs ≤ 2^a) : baseSymbol a k = 1 := by
  rw [← weight_sum a]
  refine sum_congr rfl fun u _ => ?_
  have hu := mode_bound a u
  split <;> first | rfl | omega

theorem base_high {a : ℕ} {k : ℤ} (h : 9 * 2^a < k.natAbs) : baseSymbol a k = 0 := by
  refine sum_eq_zero fun u _ => ?_
  have hu := mode_bound a u
  split <;> first | rfl | omega


theorem base_shift {a r : ℕ} (b : ℤ) (hr : b.natAbs + 9 * 2^a ≤ r)
    (x : UnitAddCircle) :
    ∑ k ∈ arc r, (baseSymbol a (k-b) : ℂ) * fourier k x = fourier b x * smooth a x := by
  simp only [baseSymbol, Complex.ofReal_sum, sum_mul]
  rw [sum_comm, smooth, fourth_expansion, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
    ← sum_filter, sum_mul, mul_sum]
  have hu := mode_bound a u
  refine sum_nbij' (fun k => k - b - mode a u) (fun k => k + b + mode a u)
    (fun k hk => mem_arc.mpr (mem_filter.mp hk).2) ?_ (fun _ _ => by omega)
    (fun _ _ => by omega) ?_
  · intro j hj
    rw [mem_arc] at hj
    rw [mem_filter, mem_arc]
    omega
  · intro k _
    have hh : fourier k x =
        fourier b x * (fourier (k-b-mode a u) x * fourier (mode a u) x) := by
      rw [← fourier_add, ← fourier_add, show b+(k-b-mode a u+mode a u) = k by omega]
    linear_combination (weight a : ℂ) * hh

def shift (a : ℕ) : ℤ := 16 * ((2:ℕ)^a : ℤ)

def symbol (w : Bool) (a : ℕ) (k : ℤ) : ℝ :=
  if w then baseSymbol a k - 2*baseSymbol a (k-shift a) + baseSymbol a (k-(shift a+shift a))
  else baseSymbol a k

theorem symbol_low (w : Bool) {a : ℕ} {k : ℤ} (h : k.natAbs ≤ 2^a) :
    symbol w a k = 1 := by
  have ht : 0 < (2:ℕ)^a := by positivity
  unfold symbol
  split
  · rw [base_low h, base_high (k := k - shift a) (by unfold shift; omega),
      base_high (k := k - (shift a + shift a)) (by unfold shift; omega)]
    ring
  · exact base_low h

theorem symbol_high (w : Bool) {a : ℕ} {k : ℤ} (h : 41 * 2^a < k.natAbs) :
    symbol w a k = 0 := by
  unfold symbol
  split
  · rw [base_high (k := k) (by omega), base_high (k := k - shift a) (by unfold shift; omega),
      base_high (k := k - (shift a + shift a)) (by unfold shift; omega)]
    ring
  · exact base_high (by omega)

theorem symbol_expansion (w : Bool) {a r : ℕ} (hr : 41 * 2^a ≤ r)
    (x : UnitAddCircle) :
    ∑ k ∈ arc r, (symbol w a k : ℂ) * fourier k x = window w a x := by
  have hv := base_shift (a := a) (r := r) 0 (by omega) x
  simp only [sub_zero, fourier_zero, one_mul] at hv
  cases w with
  | false => exact hv
  | true =>
    have h1 := base_shift (a := a) (r := r) (shift a) (by unfold shift; omega) x
    have h2 := base_shift (a := a) (r := r) (shift a + shift a) (by unfold shift; omega) x
    simp only [symbol, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, add_mul, sub_mul, mul_assoc, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, hv, h1, h2, fourier_add, window]
    unfold shift
    ring

end HyperbolicCross.Kernel
