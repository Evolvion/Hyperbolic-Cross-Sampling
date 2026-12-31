import HyperbolicCross.KernelScale
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap


/-!
# Local moments at a dyadic scale

The product of translated Fejér peaks defines a probability measure. The
normalization is written explicitly so that the same weights can be used
in the kernel estimates and in the removal of exceptional sets.
-/

open MeasureTheory UnitAddTorus ComplexConjugate Finset
noncomputable section
namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι]
variable {p : ℕ} {A : ℝ} {f g : (ι → UnitAddCircle) → ℂ}

/-- Reciprocal volume at a shape with four dyadic levels per increment. -/
def scale (a : ι → ℕ) : ℝ := (2:ℝ)^(4 * ∑ i, a i)

/-- A translated product of normalized Fejér peaks. -/
def bump (a : ι → ℕ) (z x : ι → UnitAddCircle) : ℝ :=
  atom (fun i ↦ 4*a i) (z-x)

def localMeasure (a : ι → ℕ) (z : ι → UnitAddCircle) :=
  (torusMeasure ι).withDensity (fun x ↦ ENNReal.ofReal (scale a * bump a z x))

def localNorm (p : ℕ) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (f : (ι → UnitAddCircle) → ℂ) : ℝ :=
  (∫ x, ‖f x‖^p ∂localMeasure a z)^((p:ℝ)⁻¹)

theorem scale_pos (a : ι → ℕ) : 0 < scale a := by
  unfold scale
  positivity

theorem bump_nonneg (a : ι → ℕ) (z x : ι → UnitAddCircle) : 0 ≤ bump a z x :=
  atom_nonneg _ _

theorem bump_le_one (a : ι → ℕ) (z x : ι → UnitAddCircle) : bump a z x ≤ 1 :=
  atom_le_one _ _

theorem bump_center (a : ι → ℕ) (z : ι → UnitAddCircle) : bump a z z = 1 := by
  rw [bump, sub_self, atom_zero]

theorem bump_continuous (a : ι → ℕ) (z : ι → UnitAddCircle) : Continuous (bump a z) :=
  (atom_continuous _).comp (continuous_const.sub continuous_id)

theorem bump_comm (a : ι → ℕ) (z x : ι → UnitAddCircle) :
    bump a z x = bump a x z := by
  have he (k : ℕ) (y : UnitAddCircle) : peak k (-y) = peak k y := by
    unfold peak
    simp only [fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
      ← map_sum, Complex.norm_conj]
  rw [bump, bump, ← neg_sub x z]
  simp only [atom, Pi.neg_apply, he]

theorem bump_mean (a : ι → ℕ) (z : ι → UnitAddCircle) :
    (∫ x, bump a z x ∂torusMeasure ι) = (scale a)⁻¹ := by
  rw [scale, mul_sum]
  simp_rw [bump_comm a z]
  exact (integral_sub_right_eq_self (atom (fun i ↦ 4*a i)) z).trans (atom_mean _)

theorem bump_normalized (a : ι → ℕ) (z : ι → UnitAddCircle) :
    scale a * (∫ x, bump a z x ∂torusMeasure ι) = 1 := by
  rw [bump_mean, mul_inv_cancel₀ (scale_pos _).ne']

instance localMeasure_probability (a : ι → ℕ) (z : ι → UnitAddCircle) :
    IsProbabilityMeasure (localMeasure a z) := by
  have hi : Integrable (fun x ↦ scale a * bump a z x) (torusMeasure ι) :=
    (continuous_const.mul (bump_continuous _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hn : ∀ x, 0 ≤ scale a * bump a z x :=
    fun x ↦ mul_nonneg (scale_pos a).le (bump_nonneg a z x)
  constructor
  rw [localMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    integral_const_mul, bump_normalized, ENNReal.ofReal_one]

theorem localMeasure_integral_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ι → ℕ) (z : ι → UnitAddCircle) (u : (ι → UnitAddCircle) → V) :
    (∫ x, u x ∂localMeasure a z) =
      scale a • (∫ x, bump a z x • u x ∂torusMeasure ι) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (scale a * bump a z x)) :=
    (measurable_const.mul (bump_continuous _ _).measurable).ennreal_ofReal
  have hn (x) := mul_nonneg (scale_pos a).le (bump_nonneg a z x)
  rw [localMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _), mul_smul, integral_smul]

theorem localMeasure_integral (a : ι → ℕ) (z : ι → UnitAddCircle)
    (u : (ι → UnitAddCircle) → ℝ) :
    (∫ x, u x ∂localMeasure a z) = scale a * (∫ x, bump a z x * u x ∂torusMeasure ι) :=
  localMeasure_integral_smul a z u

theorem localMeasure_integral_complex (a : ι → ℕ) (z : ι → UnitAddCircle)
    (u : (ι → UnitAddCircle) → ℂ) :
    (∫ x, u x ∂localMeasure a z) =
      (scale a : ℂ) * (∫ x, (bump a z x : ℂ) * u x ∂torusMeasure ι) := by
  simp only [localMeasure_integral_smul, Complex.real_smul]


/-! ## The local norm -/

theorem localNorm_nonneg (p : ℕ) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (u : (ι → UnitAddCircle) → ℂ) : 0 ≤ localNorm p a z u :=
  Real.rpow_nonneg (integral_nonneg (fun _ ↦ by positivity)) _

theorem localNorm_pow (hp : 1 ≤ p) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (u : (ι → UnitAddCircle) → ℂ) :
    localNorm p a z u ^ p = ∫ x, ‖u x‖^p ∂localMeasure a z :=
  Real.rpow_inv_natCast_pow (integral_nonneg (fun _ ↦ by positivity)) (by omega)

theorem localNorm_weighted (hp : 1 ≤ p) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (u : (ι → UnitAddCircle) → ℂ) :
    localNorm p a z u ^ p = scale a * (∫ x, bump a z x * ‖u x‖^p ∂torusMeasure ι) := by
  rw [localNorm_pow hp, localMeasure_integral]

theorem localNorm_eq (hp : 1 ≤ p) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (hf : Continuous f) :
    localNorm p a z f = lpNorm f (p:ENNReal) (localMeasure a z) := by
  have hp0 : (p:ENNReal) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 (ENNReal.natCast_ne_top _)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast]
  simp only [localNorm, Real.rpow_natCast]

theorem localNorm_add (hp : 1 ≤ p) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (hf : Continuous f) (hg : Continuous g) :
    localNorm p a z (f + g) ≤ localNorm p a z f + localNorm p a z g := by
  rw [localNorm_eq hp a z (hf.add hg), localNorm_eq hp a z hf, localNorm_eq hp a z hg]
  exact lpNorm_add_le (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    (by exact_mod_cast hp)

theorem localNorm_sub (hp : 1 ≤ p) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (hf : Continuous f) (hg : Continuous g) :
    localNorm p a z (f - g) ≤ localNorm p a z f + localNorm p a z g := by
  rw [localNorm_eq hp a z (hf.sub hg), localNorm_eq hp a z hf, localNorm_eq hp a z hg]
  exact lpNorm_sub_le (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    (by exact_mod_cast hp)

theorem localNorm_sum {J : Type*} (hp : 1 ≤ p) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (s : Finset J) (u : J → (ι → UnitAddCircle) → ℂ) (hc : ∀ i ∈ s, Continuous (u i)) :
    localNorm p a z (∑ i ∈ s, u i) ≤ ∑ i ∈ s, localNorm p a z (u i) := by
  have hsum : Continuous (∑ i ∈ s, u i) := by
    simpa only [← Finset.sum_apply] using continuous_finsetSum s hc
  rw [localNorm_eq hp a z hsum]
  refine (lpNorm_sum_le (f := u) (s := s)
    (fun i hi ↦ (hc i hi).memLp_of_hasCompactSupport (.of_compactSpace _))
    (by exact_mod_cast hp : 1 ≤ (p:ENNReal))).trans_eq ?_
  exact sum_congr rfl fun i hi ↦ (localNorm_eq hp a z (hc i hi)).symm

theorem localNorm_le (hp : 1 ≤ p) (a : ι → ℕ) (z : ι → UnitAddCircle)
    (hA : 0 ≤ A) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ A) :
    localNorm p a z f ≤ A := by
  apply le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hA
  rw [localNorm_pow hp]
  calc
    _ ≤ (∫ _ : ι → UnitAddCircle, A^p ∂localMeasure a z) := by
      exact integral_mono ((hf.norm.pow p).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const _) (fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hb x) _)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- The selected coordinate lies above the local averaging scale and in the
specified band. For j below a i the generating set is empty. -/
def bandSpace (a : ι → ℕ) (i : ι) (j : ℕ) :
    Submodule ℂ ((ι → UnitAddCircle) → ℂ) :=
  Submodule.span ℂ {f | ∃ m : ι → ℤ, a i ≤ j ∧ 2^(4*j) < (m i).natAbs ∧
    (m i).natAbs ≤ 41 * 2^(4*(j+1)) ∧ f = fun x ↦ mFourier m x}

end HyperbolicCross.Kernel

