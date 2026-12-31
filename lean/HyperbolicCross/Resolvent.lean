import HyperbolicCross.MeanSquare
import HyperbolicCross.CircleSmall


/-!
# Resolvent on a measurable part of the torus

The mean-square estimate prevents a polynomial in the enlarged cross from
concentrating on the missing part F. For Fourier coefficients between zero
and one, pairing the multiplier output with its input controls its total
energy. Combining these estimates gives a contraction on F.
-/

open MeasureTheory UnitAddTorus ComplexConjugate Finset
noncomputable section
namespace HyperbolicCross.Energy

variable {ι : Type} [Fintype ι] {δ A : ℝ} {N : ℕ}
variable {u f : (ι → UnitAddCircle) → ℂ} {F : Set (ι → UnitAddCircle)}

/-- The mean-square theorem, with the circle estimate at rate 16 discharged. -/
theorem mean_square_unconditional (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = d →
      Estimate ι ((1/16:ℝ)^(d+1)) A :=
  mean_square d (by norm_num : (0:ℝ) < 16) circle_small_sixteen

/-- Testing the empty missing set on a constant gives the necessary lower
bound on the prefactor, even if a later test function vanishes. -/
theorem Estimate.one_le (he : Estimate ι δ A) (hd : 0 ≤ δ) : 1 ≤ A := by
  have hc : (fun _ : ι → UnitAddCircle ↦ (1:ℂ)) ∈ crossSpace ι 1 := by
    refine Submodule.subset_span ⟨0, by simp, ?_⟩
    funext x
    rw [mFourier_zero]
    rfl
  have hh := he 1 le_rfl _ hc ∅ MeasurableSet.empty (by simpa using hd)
  simpa [mass] using hh

/-- Finite Fourier multiplier with real symbol σ. -/
def multiplier (s : Finset (ι → ℤ)) (σ : (ι → ℤ) → ℝ)
    (u : (ι → UnitAddCircle) → ℂ) (x : ι → UnitAddCircle) :=
  ∑ k ∈ s, (σ k : ℂ) * coeff u k * mFourier k x

theorem multiplier_eq_sum (s : Finset (ι → ℤ)) (σ : (ι → ℤ) → ℝ)
    (u : (ι → UnitAddCircle) → ℂ) :
    multiplier s σ u = ∑ k ∈ s, ((σ k : ℂ) * coeff u k) • (fun x ↦ mFourier k x) := by
  funext x
  simp only [multiplier, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem multiplier_mem {s : Finset (ι → ℤ)} (hs : ∀ k ∈ s, cost k ≤ N)
    (σ : (ι → ℤ) → ℝ) (u : (ι → UnitAddCircle) → ℂ) :
    multiplier s σ u ∈ crossSpace ι N := by
  rw [multiplier_eq_sum]
  refine Submodule.sum_mem _ (fun k hk ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨k, hs k hk, rfl⟩

theorem multiplier_continuous (s : Finset (ι → ℤ)) (σ : (ι → ℤ) → ℝ)
    (u : (ι → UnitAddCircle) → ℂ) : Continuous (multiplier s σ u) :=
  continuous_finsetSum s fun k _ ↦ continuous_const.mul (mFourier k).continuous

theorem multiplier_coeff {s : Finset (ι → ℤ)} (σ : (ι → ℤ) → ℝ)
    (u : (ι → UnitAddCircle) → ℂ) {k : ι → ℤ} (hk : k ∈ s) :
    coeff (multiplier s σ u) k = (σ k : ℂ) * coeff u k := by
  classical
  rw [multiplier_eq_sum, coeff_sum s (fun l ↦ ((σ l : ℂ) * coeff u l) •
    (fun x ↦ mFourier l x)) (fun l _ ↦ continuous_const.mul (mFourier l).continuous)]
  simp only [coeff_smul, coeff_mode, mul_ite, mul_one, mul_zero, sum_ite_eq', hk, ite_true]

/-- Pair a multiplier with an arbitrary integrable input, including a cut-off function. -/
theorem multiplier_pairing (s : Finset (ι → ℤ)) (σ : (ι → ℤ) → ℝ)
    (u : (ι → UnitAddCircle) → ℂ) (hf : Integrable f (torusMeasure ι)) :
    (∫ x, f x * conj (multiplier s σ u x) ∂torusMeasure ι) =
      ∑ k ∈ s, conj ((σ k : ℂ) * coeff u k) * coeff f k := by
  have he (x : ι → UnitAddCircle) :
      f x * conj (multiplier s σ u x) =
        ∑ k ∈ s, conj ((σ k : ℂ) * coeff u k) * (f x * conj (mFourier k x)) := by
    simp only [multiplier, map_sum, map_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum s (fun k _ ↦ (integrable_coeff hf k).const_mul _)]
  exact sum_congr rfl fun _ _ ↦ integral_const_mul _ _


/-- The diagonal symbol condition σ² ≤ σ gives the energy inequality used
in the contraction. It concerns a quadratic form, with no pointwise sign
assumption on the kernel. -/
theorem multiplier_energy (s : Finset (ι → ℤ)) (σ : (ι → ℤ) → ℝ)
    (hσ : ∀ k ∈ s, σ k ∈ Set.Icc (0:ℝ) 1) (hu : Integrable u (torusMeasure ι)) :
    mass (multiplier s σ u) ≤
      (∫ x, u x * conj (multiplier s σ u x) ∂torusMeasure ι).re := by
  let g := multiplier s σ u
  have hg : Integrable g (torusMeasure ι) :=
    (multiplier_continuous s σ u).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : mass g = (∫ x, g x * conj (multiplier s σ u x) ∂torusMeasure ι).re := by
    change mass g = (∫ x, g x * conj (g x) ∂torusMeasure ι).re
    simp only [Complex.mul_conj, integral_complex_ofReal, Complex.ofReal_re, mass,
      Complex.sq_norm]
  rw [he, multiplier_pairing s σ u hg, multiplier_pairing s σ u hu, Complex.re_sum,
    Complex.re_sum]
  refine sum_le_sum fun k hk ↦ ?_
  unfold g
  rw [multiplier_coeff σ u hk]
  have hid (z : ℂ) (t : ℝ) :
      (conj ((t:ℂ) * z) * ((t:ℂ) * z)).re = t^2 * ‖z‖^2 ∧
      (conj ((t:ℂ) * z) * z).re = t * ‖z‖^2 := by
    constructor
    · rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    · rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj z) z, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]
  rw [(hid _ _).1, (hid _ _).2]
  exact mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_of_le_one_left (hσ k hk).1 (hσ k hk).2) (sq_nonneg _)

/-- Pairing with the truncated input on the full torus is the pairing with
the original function restricted to F. -/
theorem multiplier_local_energy (s : Finset (ι → ℤ)) (σ : (ι → ℤ) → ℝ)
    (hσ : ∀ k ∈ s, σ k ∈ Set.Icc (0:ℝ) 1)
    (hf : MemLp f 2 (torusMeasure ι)) (hF : MeasurableSet F) :
    mass (multiplier s σ (F.indicator f)) ≤
      Real.sqrt (∫ x in F, ‖f x‖^2 ∂torusMeasure ι) *
      Real.sqrt (∫ x in F, ‖multiplier s σ (F.indicator f) x‖^2 ∂torusMeasure ι) := by
  let g := multiplier s σ (F.indicator f)
  have hg : Continuous g := multiplier_continuous s σ _
  have hfi : Integrable f (torusMeasure ι) :=
    hf.integrable (by norm_num)
  have he : (∫ x, F.indicator f x * conj (g x) ∂torusMeasure ι) =
      ∫ x in F, f x * conj (g x) ∂torusMeasure ι := by
    rw [← integral_indicator hF]
    simp only [Set.indicator_mul_left F f (fun x ↦ conj (g x))]
  have hh := multiplier_energy s σ hσ (hfi.indicator hF)
  rw [he] at hh
  have hc := projection_pairing (μ := (torusMeasure ι).restrict F)
    hf.aestronglyMeasurable.restrict hg.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).integrableOn
    ((hg.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  refine hh.trans ((Complex.re_le_norm _).trans (le_of_sq_le_sq ?_ (by positivity)))
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
  exact hc


/-- If the output has little energy on F and is controlled by its pairing
with a function supported there, its restricted norm contracts by 1−1/B. -/
theorem contraction_scalar {B a b W : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hpair : W ≤ a*b) (hout : W ≤ B * (W-b^2)) :
    b ≤ (1-B⁻¹) * a := by
  have hpos : 0 < B := lt_of_lt_of_le one_pos hB
  have hnonneg : 0 ≤ 1 - B⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hB)
  by_cases hb : 0 < b
  · have hsmall := (inv_mul_le_iff₀ hpos).mpr hout
    apply le_of_mul_le_mul_right _ hb
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpair hnonneg)
    linarith only [hsmall]
  · exact (le_of_not_gt hb).trans (mul_nonneg hnonneg ha)

/-- Apply the uniform mean-square estimate to the output of the multiplier.
The frequency condition is imposed solely on the output. -/
theorem multiplier_contraction (hA : 0 < A) (he : Estimate ι δ A) (hN : 1 ≤ N)
    (s : Finset (ι → ℤ)) (hs : ∀ k ∈ s, cost k ≤ N)
    (σ : (ι → ℤ) → ℝ) (hσ : ∀ k ∈ s, σ k ∈ Set.Icc (0:ℝ) 1)
    (hf : MemLp f 2 (torusMeasure ι)) (hF : MeasurableSet F) (hb : (torusMeasure ι).real F ≤ δ) :
    Real.sqrt (∫ x in F, ‖multiplier s σ (F.indicator f) x‖^2 ∂torusMeasure ι) ≤
      (1 - (A * Real.exp (A * ((N:ℝ) * (torusMeasure ι).real F)))⁻¹) *
        Real.sqrt (∫ x in F, ‖f x‖^2 ∂torusMeasure ι) := by
  let g := multiplier s σ (F.indicator f)
  have hc : Continuous g := multiplier_continuous s σ _
  have hg : g ∈ crossSpace ι N := multiplier_mem hs σ _
  have hout := he N hN g hg F hF hb
  rw [setIntegral_compl (f := fun x ↦ ‖g x‖^2) hF ((hc.norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _))] at hout
  have hδ : 0 ≤ δ := measureReal_nonneg.trans hb
  have ht := Real.one_le_exp (mul_nonneg hA.le
    (mul_nonneg (Nat.cast_nonneg N) (measureReal_nonneg (μ := torusMeasure ι) (s := F))))
  refine contraction_scalar (one_le_mul_of_one_le_of_one_le (he.one_le hδ) ht)
    (Real.sqrt_nonneg _) (multiplier_local_energy s σ hσ hf hF) ?_
  rw [Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
  exact hout

private theorem local_sqrt_mass (F : Set (ι → UnitAddCircle)) (hf : Continuous f) :
    Real.sqrt (∫ x in F, ‖f x‖^2 ∂torusMeasure ι) =
      lpNorm f 2 ((torusMeasure ι).restrict F) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, Real.sqrt_eq_rpow, one_div, ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]

theorem local_triangle {g : (ι → UnitAddCircle) → ℂ}
    (F : Set (ι → UnitAddCircle)) (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt (∫ x in F, ‖f x‖^2 ∂torusMeasure ι) ≤
      Real.sqrt (∫ x in F, ‖g x‖^2 ∂torusMeasure ι) +
      Real.sqrt (∫ x in F, ‖f x - g x‖^2 ∂torusMeasure ι) := by
  rw [local_sqrt_mass F hf, local_sqrt_mass F hg,
    local_sqrt_mass (f := fun x ↦ f x - g x) F (hf.sub hg)]
  exact lpNorm_le_lpNorm_add_lpNorm_sub'
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _)) (by norm_num)

/-- Resolvent on F. Neither membership in a polynomial space nor any frequency
condition on f is required. -/
theorem resolvent (hA : 0 < A) (he : Estimate ι δ A) (hN : 1 ≤ N)
    (s : Finset (ι → ℤ)) (hs : ∀ k ∈ s, cost k ≤ N)
    (σ : (ι → ℤ) → ℝ) (hσ : ∀ k ∈ s, σ k ∈ Set.Icc (0:ℝ) 1)
    (hf : Continuous f) (hF : MeasurableSet F) (hb : (torusMeasure ι).real F ≤ δ) :
    Real.sqrt (∫ x in F, ‖f x‖^2 ∂torusMeasure ι) ≤
      A * Real.exp (A * ((N:ℝ) * (torusMeasure ι).real F)) *
        Real.sqrt (∫ x in F, ‖f x - multiplier s σ (F.indicator f) x‖^2 ∂torusMeasure ι) := by
  have hc := multiplier_contraction hA he hN s hs σ hσ
    (hf.memLp_of_hasCompactSupport (.of_compactSpace _)) hF hb
  have ht := local_triangle F hf (multiplier_continuous s σ (F.indicator f))
  apply (inv_mul_le_iff₀ (mul_pos hA (Real.exp_pos _))).mp
  linarith only [hc, ht]

end HyperbolicCross.Energy

