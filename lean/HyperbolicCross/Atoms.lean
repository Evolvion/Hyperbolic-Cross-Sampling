import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Dyadic Fejér peaks on the probability torus

These definitions use the actual circle characters. The overlap estimate needs
only univariate normalization and products. The frequency check is a separate
finite Fourier expansion and allows arbitrary translates.
-/

open MeasureTheory AddCircle UnitAddTorus

noncomputable section

namespace HyperbolicCross

/-- Haar probability on the product of unit circles. -/
abbrev torusMeasure (ι : Type) [Fintype ι] : Measure (ι → UnitAddCircle) :=
  Measure.pi (fun _ : ι => (haarAddCircle : Measure UnitAddCircle))

/-- The nonnegative Fejér kernel divided by its maximum, at level a. -/
def peak (a : ℕ) (x : UnitAddCircle) : ℝ :=
  ‖∑ j : Fin (2 ^ a), fourier (j.val : ℤ) x‖ ^ 2 / ((2 : ℝ) ^ a) ^ 2

theorem peak_nonneg (a : ℕ) (x : UnitAddCircle) : 0 ≤ peak a x := by
  unfold peak
  positivity

theorem peak_le_one (a : ℕ) (x : UnitAddCircle) : peak a x ≤ 1 := by
  have H : ‖∑ j : Fin (2 ^ a), fourier (j.val : ℤ) x‖ ≤ (2 : ℝ) ^ a := by
    refine (norm_sum_le _ _).trans ?_
    simp only [fourier_apply, Circle.norm_coe, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, le_refl]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) H 2)

theorem peak_zero (a : ℕ) : peak a 0 = 1 := by
  simp only [peak, fourier_eval_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Complex.norm_natCast]
  push_cast
  exact div_self (by positivity)

theorem peak_continuous (a : ℕ) : Continuous (peak a) := by
  unfold peak
  fun_prop

/-- Character orthogonality under Haar probability on the unit circle. -/
theorem frequency_integral (m n : ℕ) :
    (∫ x : UnitAddCircle, fourier ((m : ℤ) - n) x ∂haarAddCircle) =
      if m = n then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) m) (n : ℤ)
  simpa only [fourierCoeff, smul_eq_mul, ← fourier_add, sub_eq_add_neg, Pi.single_apply,
    Nat.cast_inj, add_comm, eq_comm] using h

/-- The two indices in the squared modulus give the positive and negative frequencies. -/
theorem peak_expansion (a : ℕ) (x : UnitAddCircle) :
    (peak a x : ℂ) =
    (∑ i : Fin (2 ^ a), ∑ j : Fin (2 ^ a), fourier ((i.val : ℤ) - j.val) x) /
      ((2 : ℂ) ^ a) ^ 2 := by
  simp only [peak, Complex.ofReal_div, Complex.sq_norm, ← Complex.mul_conj,
    Complex.ofReal_pow, Complex.ofReal_ofNat, map_sum, Finset.sum_mul, Finset.mul_sum,
    sub_eq_add_neg, fourier_add, fourier_neg]
  rw [Finset.sum_comm]

theorem peak_mean (a : ℕ) :
    (∫ x : UnitAddCircle, peak a x ∂haarAddCircle) = ((2 : ℝ) ^ a)⁻¹ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [peak_expansion]
  rw [integral_div]
  have hi (i j : Fin (2 ^ a)) :
      Integrable (fun x : UnitAddCircle => fourier ((i.val : ℤ) - j.val) x)
        haarAddCircle :=
    (fourier _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), frequency_integral]
  simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_one, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp

variable {ι : Type} [Fintype ι]

/-- A tensor peak has one dyadic level per coordinate. -/
def atom (a : ι → ℕ) (x : ι → UnitAddCircle) : ℝ :=
  ∏ i, peak (a i) (x i)

theorem atom_nonneg (a : ι → ℕ) (x : ι → UnitAddCircle) : 0 ≤ atom a x :=
  Finset.prod_nonneg (fun _ _ => peak_nonneg _ _)

theorem atom_le_one (a : ι → ℕ) (x : ι → UnitAddCircle) : atom a x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => peak_nonneg _ _) (fun _ _ => peak_le_one _ _)

theorem atom_zero (a : ι → ℕ) : atom a 0 = 1 := by
  simp only [atom, Pi.zero_apply, peak_zero, Finset.prod_const_one]

theorem atom_continuous (a : ι → ℕ) : Continuous (atom a) :=
  continuous_finsetProd _ (fun i _ => (peak_continuous (a i)).comp (continuous_apply i))

/-- The exact Haar mean depends only on the sum of the levels. -/
theorem atom_mean (a : ι → ℕ) :
    (∫ x, atom a x ∂torusMeasure ι) = ((2 : ℝ) ^ (∑ i, a i))⁻¹ := by
  unfold atom torusMeasure
  rw [integral_fintype_prod_eq_prod (fun i => peak (a i))]
  simp only [peak_mean, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

/-- At each coordinate the factor of higher resolution alone majorizes the product. -/
theorem atom_overlap (a b : ι → ℕ) :
    (∫ x, atom a x * atom b x ∂torusMeasure ι) ≤
      ((2 : ℝ) ^ (∑ i, max (a i) (b i)))⁻¹ := by
  rw [← atom_mean (fun i => max (a i) (b i))]
  refine integral_mono (((atom_continuous a).mul (atom_continuous b)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((atom_continuous _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ?_
  intro x
  simp only [atom, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (peak_nonneg _ _) (peak_nonneg _ _)) ?_
  intro i _
  rcases le_total (a i) (b i) with h | h
  · rw [max_eq_right h]
    exact mul_le_of_le_one_left (peak_nonneg _ _) (peak_le_one _ _)
  · rw [max_eq_left h]
    exact mul_le_of_le_one_right (peak_nonneg _ _) (peak_le_one _ _)

/-- The actual hyperbolic-cross polynomial space, expressed as a complex
linear span of the characters indexed by the product constraint. -/
def crossSpace (ι : Type) [Fintype ι] (N : ℕ) :
    Submodule ℂ ((ι → UnitAddCircle) → ℂ) :=
  Submodule.span ℂ {f | ∃ k : ι → ℤ,
    (∏ i, max 1 (k i).natAbs) ≤ N ∧ f = fun x => mFourier k x}

/-- Tensoring one-dimensional expansions with rectangular frequency bounds. -/
theorem tensor_mem {N : ℕ} (width : ι → ℕ) (hN : (∏ i, width i) ≤ N)
    {κ : ι → Type} [∀ i, Fintype (κ i)]
    (coeff : (i : ι) → κ i → ℂ) (mode : (i : ι) → κ i → ℤ)
    (bound : ∀ i j, max 1 (mode i j).natAbs ≤ width i)
    (f : (ι → UnitAddCircle) → ℂ)
    (expand : ∀ x, f x = ∏ i, ∑ j, coeff i j * fourier (mode i j) (x i)) :
    f ∈ crossSpace ι N := by
  classical
  have he : f = ∑ j : ∀ i, κ i, (∏ i, coeff i (j i)) •
      (fun x : ι → UnitAddCircle => mFourier (fun i => mode i (j i)) x) := by
    funext x
    rw [expand, Fintype.prod_sum (fun i j => coeff i j * fourier (mode i j) (x i))]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mFourier, ContinuousMap.coe_mk]
  rw [he]
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
  apply Submodule.subset_span
  exact ⟨fun i => mode i (j i), (Finset.prod_le_prod (fun i _ => bound i (j i))).trans hN, rfl⟩

/-- A pair of indices in the normalized geometric sum and its conjugate. -/
abbrev PeakPair (a : ℕ) := Fin (2 ^ a) × Fin (2 ^ a)

def peakMode (a : ℕ) (j : PeakPair a) : ℤ := (j.1.val : ℤ) - j.2.val

def shiftCoeff (a : ℕ) (z : UnitAddCircle) (j : PeakPair a) : ℂ :=
  fourier (peakMode a j) z / ((2 : ℂ) ^ a) ^ 2

theorem peak_mode_bound (a : ℕ) (j : PeakPair a) :
    max 1 (peakMode a j).natAbs ≤ 2 ^ a := by
  have hl := j.1.isLt
  have hr := j.2.isLt
  unfold peakMode
  omega

theorem peak_shift_expansion (a : ℕ) (x z : UnitAddCircle) :
    (peak a (x + z) : ℂ) =
    ∑ j : PeakPair a, shiftCoeff a z j * fourier (peakMode a j) x := by
  rw [peak_expansion, Fintype.sum_prod_type]
  simp only [Finset.sum_div, peakMode, shiftCoeff, fourier_apply, smul_add, toCircle_add,
    Circle.coe_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem peak_sq_expansion (a : ℕ) (x z : UnitAddCircle) :
    (peak a (x + z) : ℂ) ^ 2 =
    ∑ j : PeakPair a × PeakPair a, (shiftCoeff a z j.1 * shiftCoeff a z j.2) *
      fourier (peakMode a j.1 + peakMode a j.2) x := by
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [peak_shift_expansion, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourier_add]
  ring

/-- A translated tensor peak remains in the same frequency cross. -/
theorem atom_shift_mem (a : ι → ℕ) (z : ι → UnitAddCircle) {N : ℕ}
    (hN : (2 : ℕ) ^ (∑ i, a i) ≤ N) :
    (fun x => (atom a (x + z) : ℂ)) ∈ crossSpace ι N := by
  refine tensor_mem (fun i => 2 ^ a i) ?_ (κ := fun i => PeakPair (a i))
    (fun i => shiftCoeff (a i) (z i)) (fun i => peakMode (a i))
    (fun i => peak_mode_bound (a i)) _ ?_
  · simpa only [Finset.prod_pow_eq_pow_sum] using hN
  · intro x
    simp only [atom, Pi.add_apply, Complex.ofReal_prod, peak_shift_expansion]

/-- Squaring a peak can at most double the bandwidth in each coordinate. -/
theorem atom_shift_sq_mem (a : ι → ℕ) (z : ι → UnitAddCircle) {N : ℕ}
    (hN : (2 : ℕ) ^ (∑ i, a i) * 2 ^ Fintype.card ι ≤ N) :
    (fun x => ((atom a (x + z) ^ 2 : ℝ) : ℂ)) ∈ crossSpace ι N := by
  refine tensor_mem (fun i => 2 ^ a i * 2) ?_
    (κ := fun i => PeakPair (a i) × PeakPair (a i))
    (fun i j => shiftCoeff (a i) (z i) j.1 * shiftCoeff (a i) (z i) j.2)
    (fun i j => peakMode (a i) j.1 + peakMode (a i) j.2) ?_ _ ?_
  · simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
      Finset.card_univ] using hN
  · intro i j
    have hl := peak_mode_bound (a i) j.1
    have hr := peak_mode_bound (a i) j.2
    have ha := Int.natAbs_add_le (peakMode (a i) j.1) (peakMode (a i) j.2)
    omega
  · intro x
    simp only [atom, Pi.add_apply, Complex.ofReal_pow, Complex.ofReal_prod,
      ← Finset.prod_pow, peak_sq_expansion]

end HyperbolicCross
