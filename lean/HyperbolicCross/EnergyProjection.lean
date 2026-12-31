import HyperbolicCross.EnergyFourier

/-!
# Energy of finite Fourier projections

The only external analytic input in the exceptional-set estimate is `Fourth`.
Cauchy–Schwarz bounds the energy of the projected part supported on the
exceptional set. Orthogonality identifies that energy with the finite
sum of squared coefficients, including for discontinuous observations.
-/

noncomputable section
namespace HyperbolicCross.Energy

open Finset MeasureTheory AddCircle UnitAddTorus ComplexConjugate

variable {ι : Type} [Fintype ι]

/-- Cauchy–Schwarz in squared form, with real-valued integrals of norms. -/
lemma projection_cauchy {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] {f g : X → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖^2) μ) (hg2 : Integrable (fun x => ‖g x‖^2) μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ)^2 ≤ (∫ x, ‖f x‖^2 ∂μ) * (∫ x, ‖g x‖^2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq_norm hf).mpr hf2
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq_norm hg).mpr hg2
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
  have hp : 0 ≤ (∫ x, ‖f x‖ * ‖g x‖ ∂μ) := integral_nonneg (fun _ => by positivity)
  refine (pow_le_pow_left₀ hp hc 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- Squared norm of a complex pairing on an arbitrary measure space. -/
lemma projection_pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖^2) μ) (hg2 : Integrable (fun x => ‖g x‖^2) μ) :
    ‖∫ x, f x * conj (g x) ∂μ‖^2 ≤ (∫ x, ‖f x‖^2 ∂μ) * (∫ x, ‖g x‖^2 ∂μ) := by
  have hh := norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x))
  simp only [norm_mul, Complex.norm_conj] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (projection_cauchy hf hg hf2 hg2)

/-- The fourth moment controls the energy restricted to a set. -/
lemma projection_restricted {g : (ι → UnitAddCircle) → ℂ} (hg : Continuous g)
    (E : Set (ι → UnitAddCircle)) :
    (∫ x in E, ‖g x‖^2 ∂torusMeasure ι)^2 ≤
      (torusMeasure ι).real E * (∫ x, ‖g x‖^4 ∂torusMeasure ι) := by
  have hi : Integrable (fun x => ‖g x‖^4) (torusMeasure ι) :=
    (hg.norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc := projection_cauchy (μ := (torusMeasure ι).restrict E)
    (f := fun _ => (1:ℝ)) (g := fun x => ‖g x‖^2) (by fun_prop) (by fun_prop)
    (integrable_const _) (by
      simp only [Real.norm_eq_abs, abs_pow, abs_norm, ← pow_mul]
      exact hi.integrableOn)
  simp only [norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_pow, abs_norm,
    ← pow_mul, setIntegral_const, smul_eq_mul, mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (Filter.Eventually.of_forall fun _ => by positivity)) measureReal_nonneg)

/-- Concentration estimate for any polynomial to which the fourth-moment
hypothesis applies. -/
lemma projection_concentration {P : ℝ} (hp : 0 ≤ P) (h4 : Fourth ι P) {M : ℕ}
    (hm : 1 ≤ M) {g : (ι → UnitAddCircle) → ℂ} (hg : Continuous g)
    (hmem : g ∈ crossSpace ι M) (E : Set (ι → UnitAddCircle)) :
    (∫ x in E, ‖g x‖^2 ∂torusMeasure ι) ≤
      P * Real.sqrt ((M:ℝ)*(torusMeasure ι).real E) * mass g := by
  have hmass : 0 ≤ mass g := integral_nonneg (fun _ => sq_nonneg _)
  have hpos : 0 ≤ (∫ x in E, ‖g x‖^2 ∂torusMeasure ι) := integral_nonneg (fun _ => sq_nonneg _)
  apply (pow_le_pow_iff_left₀ hpos (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
  refine (projection_restricted hg E).trans ((mul_le_mul_of_nonneg_left
    (h4 M hm g hmem) measureReal_nonneg).trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Projection onto a finite set of characters. -/
def projection (s : Finset (ι → ℤ)) (f : (ι → UnitAddCircle) → ℂ) :
    (ι → UnitAddCircle) → ℂ := ∑ k ∈ s, coeff f k • (fun x => mFourier k x)

lemma projection_term_continuous (f : (ι → UnitAddCircle) → ℂ) (k : ι → ℤ) :
    Continuous (coeff f k • (fun x => mFourier k x)) := by
  exact continuous_const.mul (mFourier k).continuous

lemma projection_continuous (s : Finset (ι → ℤ)) (f : (ι → UnitAddCircle) → ℂ) :
    Continuous (projection s f) := by
  unfold projection
  convert continuous_finsetSum (f := fun k => coeff f k • (fun x => mFourier k x))
    s (fun k _ => projection_term_continuous f k) using 1
  funext x
  rw [Finset.sum_apply]

lemma projection_mem {s : Finset (ι → ℤ)} {M : ℕ} (hs : ∀ k ∈ s, cost k ≤ M)
    (f : (ι → UnitAddCircle) → ℂ) : projection s f ∈ crossSpace ι M := by
  unfold projection
  refine Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨k, hs k hk, rfl⟩

lemma projection_coeff {s : Finset (ι → ℤ)} (f : (ι → UnitAddCircle) → ℂ)
    {k : ι → ℤ} (hk : k ∈ s) : coeff (projection s f) k = coeff f k := by
  classical
  unfold projection
  rw [coeff_sum s (fun l => coeff f l • (fun x => mFourier l x))
    (fun l _ => projection_term_continuous f l)]
  simp only [coeff_smul, coeff_mode, mul_ite, mul_one, mul_zero, sum_ite_eq', hk, ite_true]

/-- The energy of the projected polynomial is exactly the finite coefficient sum. -/
lemma projection_mass (s : Finset (ι → ℤ)) (f : (ι → UnitAddCircle) → ℂ) :
    mass (projection s f) = powerSum s f := by
  have hi := (projection_continuous s f).integrable_of_hasCompactSupport
    (μ := torusMeasure ι) (.of_compactSpace _)
  have he : (∫ x, projection s f x * conj (projection s f x) ∂torusMeasure ι) =
      (powerSum s f : ℂ) := integrate_series hi (fun _ hk => projection_coeff f hk)
  apply Complex.ofReal_injective
  rw [mass, ← integral_complex_ofReal, ← he]
  simp only [Complex.sq_norm, Complex.mul_conj]

lemma projection_duality (s : Finset (ι → ℤ)) {f : (ι → UnitAddCircle) → ℂ}
    (hi : Integrable f (torusMeasure ι)) :
    ‖∫ x, f x * conj (projection s f x) ∂torusMeasure ι‖ = powerSum s f := by
  have he : (∫ x, f x * conj (projection s f x) ∂torusMeasure ι) =
      (powerSum s f : ℂ) := integrate_series hi (fun _ _ => rfl)
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)

/-- Finite Bessel inequality for arbitrary square-integrable observations. -/
theorem bessel (s : Finset (ι → ℤ)) {f : (ι → UnitAddCircle) → ℂ}
    (hi : Integrable f (torusMeasure ι))
    (hi2 : Integrable (fun x => ‖f x‖^2) (torusMeasure ι)) :
    powerSum s f ≤ mass f := by
  have hg := projection_continuous s f
  have hc := projection_pairing hi.aestronglyMeasurable hg.aestronglyMeasurable hi2
    ((hg.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  change ‖∫ x, f x * conj (projection s f x) ∂torusMeasure ι‖^2 ≤
    mass f * mass (projection s f) at hc
  rw [projection_duality s hi, projection_mass, sq] at hc
  by_cases hp : 0 < powerSum s f
  · exact le_of_mul_le_mul_right hc hp
  · exact (le_of_not_gt hp).trans (integral_nonneg (fun _ => sq_nonneg _))

/-- Multiplication by the indicator moves the dual pairing to the restricted
measure. The polynomial being tested is the projection of the missing part. -/
lemma projection_missing {P : ℝ} (hp : 0 ≤ P) (h4 : Fourth ι P) {M : ℕ}
    (hm : 1 ≤ M) (s : Finset (ι → ℤ)) (hs : ∀ k ∈ s, cost k ≤ M)
    {f : (ι → UnitAddCircle) → ℂ} (hf : MemLp f 2 (torusMeasure ι))
    {E : Set (ι → UnitAddCircle)} (he : MeasurableSet E) :
    powerSum s (E.indicator f) ≤ P * Real.sqrt ((M:ℝ)*(torusMeasure ι).real E) * mass f := by
  let g := projection s (E.indicator f)
  let a := P * Real.sqrt ((M:ℝ)*(torusMeasure ι).real E)
  have hg : Continuous g := projection_continuous _ _
  have hfi : Integrable f (torusMeasure ι) := hf.integrable (by norm_num)
  have hfi2 : Integrable (fun x => ‖f x‖^2) (torusMeasure ι) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgi2 : Integrable (fun x => ‖g x‖^2) (torusMeasure ι) :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd : ‖∫ x in E, f x * conj (g x) ∂torusMeasure ι‖ = powerSum s (E.indicator f) := by
    rw [← integral_indicator he]
    simp only [Set.indicator_mul_left E f (fun x => conj (g x))]
    exact projection_duality s (hfi.indicator he)
  have hc := projection_pairing (μ := (torusMeasure ι).restrict E)
    hf.aestronglyMeasurable.restrict hg.aestronglyMeasurable hfi2.integrableOn hgi2.integrableOn
  rw [hd] at hc
  have he1 : (∫ x in E, ‖f x‖^2 ∂torusMeasure ι) ≤ mass f :=
    setIntegral_le_integral hfi2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have he2 : (∫ x in E, ‖g x‖^2 ∂torusMeasure ι) ≤ a * powerSum s (E.indicator f) := by
    rw [← projection_mass]
    exact projection_concentration hp h4 hm hg (projection_mem hs _) E
  have hm0 : 0 ≤ mass f := integral_nonneg (fun _ => sq_nonneg _)
  by_cases hpos : 0 < powerSum s (E.indicator f)
  · apply le_of_mul_le_mul_right _ hpos
    rw [← sq]
    exact hc.trans ((mul_le_mul he1 he2 (integral_nonneg (fun _ => sq_nonneg _)) hm0).trans_eq
      (by unfold a; ring))
  · exact (le_of_not_gt hpos).trans (by positivity)

/-- Split the Fourier coefficient sum into observed and missing energies. -/
lemma projection_split (s : Finset (ι → ℤ)) {f : (ι → UnitAddCircle) → ℂ}
    (hi : Integrable f (torusMeasure ι))
    {E : Set (ι → UnitAddCircle)} (he : MeasurableSet E) :
    powerSum s f ≤ 2 * powerSum s (Eᶜ.indicator f) + 2 * powerSum s (E.indicator f) := by
  unfold powerSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun k _ => ?_)
  have hsplit : coeff f k = coeff (E.indicator f) k + coeff (Eᶜ.indicator f) k := by
    unfold coeff
    simp only [← Set.indicator_mul_left E f (fun x => conj (mFourier k x)),
      ← Set.indicator_mul_left Eᶜ f (fun x => conj (mFourier k x)),
      integral_indicator he, integral_indicator he.compl]
    exact (integral_add_compl he (integrable_coeff hi k)).symm
  rw [hsplit]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖coeff (E.indicator f) k‖ - ‖coeff (Eᶜ.indicator f) k‖)]

/-- A finite frequency block is controlled by its observed coefficients
and a missing-energy term proportional to the square root of the volume. -/
theorem project {P : ℝ} (hp : 0 ≤ P) (h4 : Fourth ι P) {M : ℕ} (hm : 1 ≤ M)
    (s : Finset (ι → ℤ)) (hs : ∀ k ∈ s, cost k ≤ M)
    {f : (ι → UnitAddCircle) → ℂ} (hf : Continuous f)
    {E : Set (ι → UnitAddCircle)} (he : MeasurableSet E) :
    powerSum s f ≤ 2 * powerSum s (Eᶜ.indicator f) +
      2 * P * Real.sqrt ((M:ℝ)*(torusMeasure ι).real E) * mass f := by
  have hi := hf.integrable_of_hasCompactSupport (μ := torusMeasure ι) (.of_compactSpace _)
  refine (projection_split s hi he).trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_left (projection_missing hp h4 hm s hs
      (hf.memLp_of_hasCompactSupport (.of_compactSpace _)) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end HyperbolicCross.Energy
