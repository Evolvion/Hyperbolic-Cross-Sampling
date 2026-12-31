import HyperbolicCross.EnergyProduct
import HyperbolicCross.EnergyFourier
import HyperbolicCross.EnergyProjection


/-!
# Mean-square propagation by adjoining one torus coordinate

The missing set and the function are sliced at a fixed circle coordinate.
Fubini supplies the mean fibre size and the two total energies. The Fourier
blocks supply coefficient functions for the abstract weighted estimate.
-/

open MeasureTheory AddCircle UnitAddTorus ComplexConjugate Finset
noncomputable section
namespace HyperbolicCross.Energy

variable {ι : Type} [Fintype ι] {N : ℕ}
variable {f : (Option ι → UnitAddCircle) → ℂ} {E : Set (Option ι → UnitAddCircle)}

/-- Missing points in the fibre over y. -/
def fibre (E : Set (Option ι → UnitAddCircle)) (y : UnitAddCircle) :=
  (assemble y) ⁻¹' E

/-- The function on the fibre over y. -/
def valueAt (f : (Option ι → UnitAddCircle) → ℂ) (y : UnitAddCircle) :=
  f ∘ assemble y

/-- Fibre volume in bandwidth units. -/
def width (N : ℕ) (E : Set (Option ι → UnitAddCircle)) (y : UnitAddCircle) :=
  (N:ℝ) * (torusMeasure ι).real (fibre E y)

theorem measurable_fibre (hE : MeasurableSet E) (y : UnitAddCircle) :
    MeasurableSet (fibre E y) :=
  hE.preimage (measurable_assemble.comp measurable_prodMk_left)

omit [Fintype ι] in
theorem continuous_valueAt (hf : Continuous f) (y : UnitAddCircle) :
    Continuous (valueAt f y) :=
  hf.comp (continuous_assemble.comp (continuous_const.prodMk continuous_id))

omit [Fintype ι] in
theorem cut_valueAt (E : Set (Option ι → UnitAddCircle))
    (f : (Option ι → UnitAddCircle) → ℂ) (y : UnitAddCircle) :
    valueAt (Eᶜ.indicator f) y = (fibre E y)ᶜ.indicator (valueAt f y) := by
  funext x
  exact (Set.indicator_comp_right (s := Eᶜ) (g := f) (assemble y)).symm

theorem measurable_width (hE : MeasurableSet E) (N : ℕ) : Measurable (width N E) := by
  have hs := hE.preimage measurable_assemble
  exact measurable_const.mul (measurable_measure_prodMk_left hs).ennreal_toReal

theorem integrable_width (hE : MeasurableSet E) (N : ℕ) :
    Integrable (width N E) haarAddCircle := by
  have hs := hE.preimage measurable_assemble
  have hi := Measure.integrable_measure_prodMk_left (μ := haarAddCircle)
    (ν := torusMeasure ι) hs (by finiteness)
  exact hi.const_mul _

theorem width_nonneg (N : ℕ) (E : Set (Option ι → UnitAddCircle)) (y : UnitAddCircle) :
    0 ≤ width N E y :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem integral_width (hE : MeasurableSet E) (N : ℕ) :
    (∫ y, width N E y ∂haarAddCircle) = N * (torusMeasure (Option ι)).real E := by
  have hI : Integrable (E.indicator (1 : (Option ι → UnitAddCircle) → ℝ))
      (torusMeasure (Option ι)) := (integrable_const (1:ℝ)).indicator hE
  have hs (y : UnitAddCircle) :
      (∫ x, E.indicator (1 : (Option ι → UnitAddCircle) → ℝ) (assemble y x)
        ∂torusMeasure ι) = (torusMeasure ι).real (fibre E y) := by
    rw [← integral_indicator_one (measurable_fibre hE y)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      (Set.indicator_comp_right (s := E) (g := (1 : (Option ι → UnitAddCircle) → ℝ))
        (assemble y)).symm)
  unfold width
  rw [integral_const_mul, ← integral_indicator_one hE, integral_assemble hI]
  simp_rw [hs]


/-! ## Fubini and the observed mass -/

theorem cut_square {X : Type} (D : Set X) (u : X → ℂ) :
    (fun x ↦ ‖D.indicator u x‖^2) = D.indicator (fun x ↦ ‖u x‖^2) := by
  funext x
  by_cases hx : x ∈ D <;> simp [hx]

theorem cut_mass {D : Set (ι → UnitAddCircle)} (hD : MeasurableSet D)
    (u : (ι → UnitAddCircle) → ℂ) :
    mass (D.indicator u) = ∫ x in D, ‖u x‖^2 ∂torusMeasure ι := by
  rw [mass, cut_square, integral_indicator hD]

theorem integrable_cut_square {D : Set (ι → UnitAddCircle)} (hD : MeasurableSet D)
    {u : (ι → UnitAddCircle) → ℂ} (hu : Continuous u) :
    Integrable (fun x ↦ ‖D.indicator u x‖^2) (torusMeasure ι) := by
  rw [cut_square]
  exact ((hu.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator hD

theorem integral_fibre_mass (hf : Continuous f) :
    (∫ y, mass (valueAt f y) ∂haarAddCircle) = mass f :=
  (integral_assemble ((hf.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

theorem integral_observed (hf : Continuous f) (hE : MeasurableSet E) :
    (∫ y, mass (valueAt (Eᶜ.indicator f) y) ∂haarAddCircle) =
      ∫ z in Eᶜ, ‖f z‖^2 ∂torusMeasure (Option ι) := by
  rw [← cut_mass hE.compl f]
  exact (integral_assemble (integrable_cut_square hE.compl hf)).symm

theorem integrable_observed (hf : Continuous f) (hE : MeasurableSet E) :
    Integrable (fun y ↦ mass (valueAt (Eᶜ.indicator f) y)) haarAddCircle := by
  let T := fun z : UnitAddCircle × (ι → UnitAddCircle) ↦ assemble z.1 z.2
  have hi : Integrable (fun z ↦ ‖(Eᶜ.indicator f) (T z)‖^2)
      (haarAddCircle.prod (torusMeasure ι)) := by
    have he : (fun z ↦ ‖(Eᶜ.indicator f) (T z)‖^2) =
        (T ⁻¹' Eᶜ).indicator (fun z ↦ ‖f (T z)‖^2) := by
      funext z
      by_cases hz : T z ∈ E <;> simp [hz]
    rw [he]
    exact (((hf.comp continuous_assemble).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (hE.compl.preimage measurable_assemble)
  exact hi.integral_prod_left

theorem measurable_fibre_coeff (hf : Measurable f) (k : ι → ℤ) :
    Measurable (fun y ↦ coeff (valueAt f y) k) := by
  have hs : Measurable (fun z : UnitAddCircle × (ι → UnitAddCircle) ↦
      f (assemble z.1 z.2) * conj (mFourier k z.2)) :=
    (hf.comp measurable_assemble).mul
      ((continuous_star.comp ((mFourier k).continuous.comp continuous_snd)).measurable)
  exact (hs.stronglyMeasurable.integral_prod_right' (ν := torusMeasure ι)).measurable

theorem measurable_fibre_power (hf : Measurable f) (s : Finset (ι → ℤ)) :
    Measurable (fun y ↦ powerSum s (valueAt f y)) :=
  s.measurable_sum fun k _ ↦ (measurable_fibre_coeff hf k).norm.pow_const 2

theorem fibre_mass_nonneg (u : (ι → UnitAddCircle) → ℂ) : 0 ≤ mass u :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

theorem fibre_power_nonneg (s : Finset (ι → ℤ)) (u : (ι → UnitAddCircle) → ℂ) :
    0 ≤ powerSum s u :=
  sum_nonneg (fun _ _ ↦ sq_nonneg _)


/-! ## The induction cutoff and the bandwidth of a block -/

theorem circle_continuous {m : ℕ} {u : UnitAddCircle → ℂ} (hu : u ∈ circleSpace m) :
    Continuous u := by
  unfold circleSpace at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, _, rfl⟩ := hu
    exact (fourier k).continuous
  | zero => exact continuous_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul _ _ _ h => exact continuous_const.smul h

theorem block_scale_pos (hN : 1 ≤ N) {j : ℕ} (hj : j < Nat.log 2 N + 1) :
    1 ≤ N / 2^j := by
  refine Nat.div_pos ?_ (by positivity)
  exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_lt_succ hj)).trans
    (Nat.pow_log_le_self _ (Nat.ne_of_gt hN))

theorem block_width (N j : ℕ) (E : Set (Option ι → UnitAddCircle)) (y : UnitAddCircle) :
    ((N / 2^j : ℕ) : ℝ) * (torusMeasure ι).real (fibre E y) ≤ width N E y / 2^j := by
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le measureReal_nonneg).trans ?_
  unfold width
  push_cast
  exact le_of_eq (by ring)

variable {δ A P : ℝ}

/-- The factor 1/16 in the new exceptional-volume threshold is sufficient. -/
theorem fibre_cutoff (hE : MeasurableSet E)
    (he : (torusMeasure (Option ι)).real E ≤ δ/16) (N : ℕ) :
    16 * (∫ y, width N E y ∂haarAddCircle) ≤ N * δ := by
  rw [integral_width hE]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) N)]

theorem induction_fibre (ih : Estimate ι δ A) (hN : 1 ≤ N)
    (hE : MeasurableSet E) (y : UnitAddCircle) (hf : valueAt f y ∈ crossSpace ι N)
    (hy : width N E y ≤ N * δ) :
    mass (valueAt f y) ≤ A * Real.exp (A * width N E y) *
      mass (valueAt (Eᶜ.indicator f) y) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have he := measurable_fibre hE y
  rw [cut_valueAt, cut_mass he.compl]
  exact ih N hN _ hf _ he (le_of_mul_le_mul_left hy hn)


/-! ## Full and observed Fourier energies -/

theorem observed_bessel (hf : Continuous f) (hE : MeasurableSet E)
    (s : Finset (ι → ℤ)) (y : UnitAddCircle) :
    powerSum s (valueAt (Eᶜ.indicator f) y) ≤ mass (valueAt (Eᶜ.indicator f) y) := by
  rw [cut_valueAt]
  have hc := continuous_valueAt hf y
  have he := (measurable_fibre hE y).compl
  exact bessel s ((hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator he) (integrable_cut_square he hc)

/-- Restricting the observation to a measurable set generally destroys continuity.
Joint measurability and Bessel domination give integrability of each observed row. -/
theorem integrable_observed_power (hf : Continuous f) (hE : MeasurableSet E)
    (s : Finset (ι → ℤ)) :
    Integrable (fun y ↦ powerSum s (valueAt (Eᶜ.indicator f) y)) haarAddCircle := by
  have hm := measurable_fibre_power (hf.measurable.indicator hE.compl) s
  refine (integrable_observed hf hE).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (fibre_power_nonneg _ _)]
  exact observed_bessel hf hE s y

theorem block_bessel (hf : Continuous f) (hE : MeasurableSet E) (N : ℕ)
    (y : UnitAddCircle) :
    ∑ j ∈ range (Nat.log 2 N + 1), powerSum (block ι N j) (valueAt (Eᶜ.indicator f) y) ≤
      mass (valueAt (Eᶜ.indicator f) y) := by
  rw [block_sum]
  exact observed_bessel hf hE _ y

/-- The j argument is retained to match the row interface. The coefficient itself
does not depend on the block to which it is assigned. -/
def rowCoeff (f : (Option ι → UnitAddCircle) → ℂ) (_j : ℕ) (k : ι → ℤ)
    (y : UnitAddCircle) := coeff (valueAt f y) k

theorem block_parseval (hf : f ∈ crossSpace (Option ι) N) (y : UnitAddCircle) :
    (∑ j ∈ range (Nat.log 2 N + 1),
      Propagation.rowEnergy (block ι N) (rowCoeff f) j y) = mass (valueAt f y) := by
  change (∑ j ∈ range (Nat.log 2 N + 1), powerSum (block ι N j) (valueAt f y)) = _
  rw [block_sum]
  exact parseval (slice_cross hf y)

theorem integrable_rowCoeff (hf : f ∈ crossSpace (Option ι) N)
    {j : ℕ} {k : ι → ℤ} (hk : k ∈ block ι N j) :
    Integrable (fun y ↦ ‖rowCoeff f j k y‖^2) haarAddCircle :=
  ((circle_continuous (slice_circle hf hk)).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)


/-- The block parameter is the integer quotient N / 2^j. Replacing it by
the real quotient in the error term can only enlarge the bound. -/
theorem block_projection (hp : 0 ≤ P) (h4 : Fourth ι P) (hN : 1 ≤ N)
    (hf : Continuous f) (hE : MeasurableSet E) {j : ℕ} (hj : j < Nat.log 2 N + 1)
    (y : UnitAddCircle) :
    Propagation.rowEnergy (block ι N) (rowCoeff f) j y ≤
      2 * powerSum (block ι N j) (valueAt (Eᶜ.indicator f) y) +
      2 * P * Real.sqrt (width N E y / 2^j) * mass (valueAt f y) := by
  rw [cut_valueAt]
  refine (project hp h4 (block_scale_pos hN hj) (block ι N j) (fun _ hk ↦ block_budget hk)
    (continuous_valueAt hf y) (measurable_fibre hE y)).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (block_width N j E y)) (by positivity))
    (fibre_mass_nonneg _)) _

/-- Adjoin a torus coordinate to the mean-square estimate. The cutoff is divided
by sixteen. The new constant depends only on the previous constant, the circle
rate and the fourth-moment coefficient. The number of blocks is unrestricted. -/
theorem propagate {δ P A C : ℝ} (_hd : 0 < δ) (hp : 0 ≤ P) (ha : 0 ≤ A)
    (hC : 0 < C) (hR : CircleInput C) (h4 : Fourth ι P) (ih : Estimate ι δ A) :
    Estimate (Option ι) (δ/16)
      (Propagation.stepConstant (Propagation.rowConstant (2*C)) (2*P) A) := by
  intro N hN f hf E hE he
  have hc := cross_continuous hf
  have ht := Propagation.dimension_step_of_circle
    (n := Nat.log 2 N + 1) (μ := haarAddCircle)
    (g := fun j y ↦ powerSum (block ι N j) (valueAt (Eᶜ.indicator f) y))
    (obs := fun y ↦ mass (valueAt (Eᶜ.indicator f) y))
    (block ι N) (rowCoeff f)
    (measurable_width hE N) (integrable_width hE N) (width_nonneg N E)
    hC (by positivity : 0 ≤ 2*P) ha (fibre_cutoff hE he N)
    (fun _ _ k _ ↦ measurable_fibre_coeff hc.measurable k)
    (fun _ _ hk ↦ integrable_rowCoeff hf hk)
    (fun j _ _ hk ↦ hR (2^(j+1)) (one_le_pow₀ (by norm_num)) _ (slice_circle hf hk))
    (fun j ↦ integrable_observed_power hc hE (block ι N j))
    (fun _ _ ↦ fibre_power_nonneg _ _)
    (integrable_observed hc hE) (fun _ ↦ fibre_mass_nonneg _)
    (block_bessel hc hE N)
    (fun y hy ↦ (block_parseval hf y).trans_le
      (induction_fibre ih hN hE y (slice_cross hf y) hy))
    (fun _ hj y ↦ by
      rw [block_parseval hf y]
      exact block_projection hp h4 hN hc hE hj y)
  simp_rw [block_parseval hf] at ht
  rw [integral_fibre_mass hc, integral_width hE, integral_observed hc hE] at ht
  exact ht

end HyperbolicCross.Energy

