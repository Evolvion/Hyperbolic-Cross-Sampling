import HyperbolicCross.LocalDefs
import HyperbolicCross.EnergyFourier
import HyperbolicCross.Bands


/-!
# High bands in a local Fejér norm

A delayed partial sum and its powers stay in a low frequency strip in the
selected coordinate. The Fejér density only slightly enlarges the strip.
The current band has no frequencies in that strip, so its mixed moments
vanish. The resulting square-root bound depends only on the moment order.
-/

open MeasureTheory UnitAddTorus ComplexConjugate Finset
noncomputable section
namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι] {a : ι → ℕ} {i : ι} {b c j k m n : ℕ}
variable {f h : (ι → UnitAddCircle) → ℂ} {g : ℕ → (ι → UnitAddCircle) → ℂ}

/-- Restrict just the i-th frequency. The other coordinates are unrestricted. -/
def lowSpace (i : ι) (b : ℕ) : Submodule ℂ ((ι → UnitAddCircle) → ℂ) :=
  Submodule.span ℂ {f | ∃ m : ι → ℤ, (m i).natAbs ≤ b ∧ f = fun x ↦ mFourier m x}

theorem low_continuous (hf : f ∈ lowSpace i b) : Continuous f := by
  unfold lowSpace at hf
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨u, _, rfl⟩ := hmem
    exact (mFourier u).continuous
  | zero => exact continuous_const
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact continuous_const.smul hx

theorem low_mono (hbc : b ≤ c) : lowSpace i b ≤ lowSpace i c := by
  refine Submodule.span_mono ?_
  rintro f ⟨u, hu, rfl⟩
  exact ⟨u, hu.trans hbc, rfl⟩

theorem low_mul (hf : f ∈ lowSpace i b) (hh : h ∈ lowSpace i c) :
    f * h ∈ lowSpace i (b+c) := by
  unfold lowSpace at hf hh
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨u, hu, rfl⟩ := hmem
    induction hh using Submodule.span_induction with
    | mem h hmem =>
      obtain ⟨v, hv, rfl⟩ := hmem
      refine Submodule.subset_span ⟨u+v, ?_, ?_⟩
      · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hu hv)
      · exact funext fun _ ↦ mFourier_add.symm
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem low_pow (hf : f ∈ lowSpace i b) (m : ℕ) : f^m ∈ lowSpace i (m*b) := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine Submodule.subset_span ⟨0, by simp, ?_⟩
    funext x
    rw [mFourier_zero]
    rfl
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact low_mul ih hf

theorem low_conj (hf : f ∈ lowSpace i b) :
    (fun x ↦ conj (f x)) ∈ lowSpace i b := by
  unfold lowSpace at hf
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨u, hu, rfl⟩ := hmem
    refine Submodule.subset_span ⟨-u, ?_, ?_⟩
    · simpa only [Pi.neg_apply, Int.natAbs_neg] using hu
    · exact funext fun _ ↦ mFourier_neg.symm
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ hx hy =>
    simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ hx hy
  | smul r _ _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (conj r) hx

theorem band_low (hf : f ∈ bandSpace a i j) :
    f ∈ lowSpace i (41 * 2^(4*(j+1))) := by
  refine (Submodule.span_mono ?_) hf
  rintro g ⟨u, _, _, hu, rfl⟩
  exact ⟨u, hu, rfl⟩

theorem band_continuous (hf : f ∈ bandSpace a i j) : Continuous f :=
  low_continuous (band_low hf)

theorem band_eq_zero (hf : f ∈ bandSpace a i j) (hj : j < a i) : f = 0 := by
  unfold bandSpace at hf
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨_, h, _⟩ := hmem
    exact (hj.not_ge h).elim
  | zero => rfl
  | add _ _ _ _ hx hy => rw [hx, hy, zero_add]
  | smul _ _ _ hx => rw [hx, smul_zero]


/-- The frequency support of the averaging weight is small in each individual
coordinate. This uses the finite character expansion of the translated peak. -/
theorem bump_low (a : ι → ℕ) (z : ι → UnitAddCircle) (i : ι) :
    (fun x ↦ (bump a z x : ℂ)) ∈ lowSpace i (2^(4*a i)) := by
  classical
  let J := (k : ι) → PeakPair (4*a k)
  let modeAt (u : J) (k : ι) := peakMode (4*a k) (u k)
  let coeffAt (u : J) := ∏ k, shiftCoeff (4*a k) (-z k) (u k)
  have he : (fun x ↦ (bump a z x : ℂ)) =
      ∑ u : J, coeffAt u • (fun x ↦ mFourier (modeAt u) x) := by
    funext x
    rw [bump_comm]
    simp only [bump, atom, Pi.sub_apply, sub_eq_add_neg, Complex.ofReal_prod,
      peak_shift_expansion]
    rw [Fintype.prod_sum (κ := fun k ↦ PeakPair (4*a k))
      (fun k j ↦ shiftCoeff (4*a k) (-z k) j * fourier (peakMode (4*a k) j) (x k))]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeffAt, modeAt,
      prod_mul_distrib, mFourier, ContinuousMap.coe_mk]
    rfl
  rw [he]
  refine Submodule.sum_mem _ (fun u _ ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨modeAt u,
    (le_max_right _ _).trans (peak_mode_bound (4*a i) (u i)), rfl⟩

/-- All the Fourier coefficients in the lower strip vanish on a high band. -/
theorem band_coeff_zero (hf : f ∈ bandSpace a i j) {u : ι → ℤ}
    (hu : (u i).natAbs ≤ 2^(4*j)) : Energy.coeff f u = 0 := by
  classical
  unfold bandSpace at hf
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨v, _, hv, _, rfl⟩ := hmem
    have hne : v ≠ u := fun h ↦ hv.not_ge (h ▸ hu)
    rw [Energy.coeff_mode, ite_eq_right hne]
  | zero => simp [Energy.coeff]
  | add _ _ h₁ h₂ hx hy =>
    rw [Energy.coeff_add (band_continuous h₁) (band_continuous h₂), hx, hy, zero_add]
  | smul _ _ _ hx => rw [Energy.coeff_smul, hx, mul_zero]

theorem band_pair_zero (hf : f ∈ bandSpace a i j) (hh : h ∈ lowSpace i (2^(4*j))) :
    (∫ x, f x * conj (h x) ∂torusMeasure ι) = 0 := by
  have hc := band_continuous hf
  have hi {v : (ι → UnitAddCircle) → ℂ} (hv : v ∈ lowSpace i (2^(4*j))) :
      Integrable (fun x ↦ f x * conj (v x)) (torusMeasure ι) :=
    (hc.mul (Complex.continuous_conj.comp (low_continuous hv))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold lowSpace at hh
  induction hh using Submodule.span_induction with
  | mem h hmem =>
    obtain ⟨u, hu, rfl⟩ := hmem
    exact band_coeff_zero hf hu
  | zero => simp
  | add _ _ h₁ h₂ hx hy =>
    simp only [Pi.add_apply, map_add, mul_add, integral_add (hi h₁) (hi h₂), hx, hy, add_zero]
  | smul r _ _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm (f _) (conj r),
      integral_const_mul, hx, mul_zero]

theorem band_local_pair_zero (z : ι → UnitAddCircle)
    (hf : f ∈ bandSpace a i j) (hh : h ∈ lowSpace i b)
    (hgap : b + 2^(4*a i) ≤ 2^(4*j)) :
    (∫ x, f x * conj (h x) ∂localMeasure a z) = 0 := by
  have hzero := band_pair_zero hf (low_mono hgap (low_mul hh (bump_low a z i)))
  have he (x : ι → UnitAddCircle) :
      (bump a z x : ℂ) * (f x * conj (h x)) =
        f x * conj ((h * (fun t ↦ (bump a z t : ℂ))) x) := by
    rw [Pi.mul_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [localMeasure_integral_complex]
  simp_rw [he, hzero, mul_zero]


/-- The nonlinearity h |h|^(2m) multiplies the coordinate bandwidth by
at most 2m+1. The local density contributes one additional bandwidth. -/
theorem band_mixed_zero (z : ι → UnitAddCircle)
    (hf : f ∈ bandSpace a i j) (hh : h ∈ lowSpace i b)
    (hgap : (2*m+1)*b + 2^(4*a i) ≤ 2^(4*j)) :
    (∫ x, (f x * conj (h x)).re * ‖h x‖^(2*m) ∂localMeasure a z) = 0 := by
  let v := h * (h * (fun x ↦ conj (h x)))^m
  have hv : v ∈ lowSpace i ((2*m+1)*b) := by
    rw [show (2*m+1)*b = b + m*(b+b) by ring]
    exact low_mul hh (low_pow (low_mul hh (low_conj hh)) m)
  have he (x : ι → UnitAddCircle) :
      (f x * conj (h x)).re * ‖h x‖^(2*m) = (f x * conj (v x)).re := by
    simp only [v, Pi.mul_apply, Pi.pow_apply, Complex.mul_conj, map_mul,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_pow, pow_mul,
      Complex.sq_norm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hi : Integrable (fun x ↦ f x * conj (v x)) (localMeasure a z) :=
    ((band_continuous hf).mul (Complex.continuous_conj.comp
      (low_continuous hv))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz := band_local_pair_zero z hf hv hgap
  simp_rw [he]
  exact (integral_re hi).trans (by rw [hz, map_zero])

/-- The complete sum before index c is supported in the corresponding lower strip. -/
theorem prefix_low (hg : ∀ j < n, g j ∈ bandSpace a i j) (hc : c ≤ n) :
    bandSum g c ∈ lowSpace i (41 * 2^(4*c)) := by
  have he : bandSum g c = ∑ j ∈ range c, g j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine Submodule.sum_mem _ (fun j hj ↦ ?_)
  have hjc := mem_range.mp hj
  exact low_mono (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_le_mul_left 4 hjc)))
    (band_low (hg j (hjc.trans_le hc)))

theorem prefix_zero (hg : ∀ j < n, g j ∈ bandSpace a i j) (hc : c ≤ n)
    (ha : c ≤ a i) : bandSum g c = 0 := by
  funext x
  refine sum_eq_zero fun j hj ↦ ?_
  have hjc := mem_range.mp hj
  rw [band_eq_zero (hg j (hjc.trans_le hc)) (hjc.trans_le ha), Pi.zero_apply]

/-- At moment order 2k a delay of k+1 bands suffices since the scales grow by 16. -/
theorem delay_size (k : ℕ) : 82*k + 1 ≤ 2^(4*(k+1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.mul_succ 4 (k+1), pow_add]
    have h : 16 ≤ 2^(4*(k+1)) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 4 ≤ 4*(k+1))
    omega

theorem delay_gap {t : ℕ} (ht : t < j - (k+1)) (hm : m < k) :
    (2*m+1) * (41 * 2^(4*(j-(k+1)))) + 2^(4*t) ≤ 2^(4*j) := by
  let c := j-(k+1)
  have hc : c+(k+1) = j := by unfold c; omega
  have hsmall : 2^(4*t) ≤ 2^(4*c) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 4 ht.le)
  calc
    _ ≤ (2*m+1) * (41 * 2^(4*c)) + 2^(4*c) := Nat.add_le_add_left hsmall _
    _ = ((2*m+1)*41 + 1)*2^(4*c) := by ring
    _ ≤ 2^(4*(k+1))*2^(4*c) :=
      Nat.mul_le_mul_right _ ((show (2*m+1)*41 + 1 ≤ 82*k + 1 by omega).trans
        (delay_size k))
    _ = _ := by rw [← pow_add, ← Nat.mul_add, Nat.add_comm (k+1) c, hc]


/-- The gap works also for initial bands. If the prefix ends before the
averaging level, it is identically zero. -/
theorem delayed_cancellation (z : ι → UnitAddCircle)
    (hg : ∀ j < n, g j ∈ bandSpace a i j) (hj : j < n) (hm : m < k) :
    (∫ x, (g j x * conj (bandSum g (j-(k+1)) x)).re *
      ‖bandSum g (j-(k+1)) x‖^(2*m) ∂localMeasure a z) = 0 := by
  have hc : j-(k+1) ≤ n := by omega
  by_cases ha : a i < j-(k+1)
  · exact band_mixed_zero z (hg j hj) (prefix_low hg hc) (delay_gap ha hm)
  · rw [prefix_zero hg hc (le_of_not_gt ha)]
    simp

/-- All dependence on the moment order and the fixed frequency gap. -/
def localBandConstant (k : ℕ) :=
  (bandsConstant k)^(((2*k:ℕ):ℝ)⁻¹) * (((k+1:ℕ):ℝ)+1)

theorem localBandConstant_nonneg (k : ℕ) : 0 ≤ localBandConstant k := by
  have hc := bandsConstant_nonneg k
  unfold localBandConstant
  positivity

/-- Weighted high-band estimate. Its constant is independent of the number
of coordinates, band count, centre and averaging levels. -/
theorem bands_local {A : ℝ} (hk : 1 ≤ k) (hA : 0 ≤ A) (a : ι → ℕ)
    (z : ι → UnitAddCircle) (i : ι)
    (hg : ∀ j < n, g j ∈ bandSpace a i j) (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A) :
    localNorm (2*k) a z (∑ j ∈ range n, g j) ≤ localBandConstant k * Real.sqrt n * A := by
  have he : (∑ j ∈ range n, g j) = bandSum g n := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact bands_norm (μ := localMeasure a z) (r := k+1) hk hA
    (fun j hj ↦ (band_continuous (hg j hj)).measurable) hb
    (fun _ hj _ hm ↦ delayed_cancellation z hg hj hm)

end HyperbolicCross.Kernel

