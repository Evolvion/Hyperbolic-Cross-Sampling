import HyperbolicCross.KernelNorm
import HyperbolicCross.Resolvent
import HyperbolicCross.MomentUpperDefs
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The torus operator and exact reproduction

Its integral and multiplier descriptions agree on integrable inputs,
including all the missing-set restrictions.
-/

open MeasureTheory AddCircle UnitAddTorus ComplexConjugate Finset

noncomputable section
namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι]

theorem mode_sub (k : ι → ℤ) (x y : ι → UnitAddCircle) :
    mFourier k (x-y) = mFourier k x * conj (mFourier k y) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply, fourier_apply, sub_eq_add_neg,
    smul_add, smul_neg, toCircle_add, toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj,
    prod_mul_distrib, map_prod]

def act (w : Bool) (s : ℕ) (S : Finset (ι → ℕ))
    (f : (ι → UnitAddCircle) → ℂ) (x : ι → UnitAddCircle) : ℂ :=
  ∫ y, poly w s S (x-y) * f y ∂torusMeasure ι

theorem poly_integrable (w : Bool) (s : ℕ) (S : Finset (ι → ℕ))
    {f : (ι → UnitAddCircle) → ℂ} (hf : Integrable f (torusMeasure ι)) (x : ι → UnitAddCircle) :
    Integrable (fun y => poly w s S (x-y) * f y) (torusMeasure ι) := by
  let K (y : ι → UnitAddCircle) := poly w s S (x-y)
  have hc : Continuous K := (poly_continuous _ _ _).comp (continuous_const.sub continuous_id)
  obtain ⟨C,hC⟩ := isCompact_range hc |>.isBounded.exists_norm_le
  exact hf.bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hC (K y) (Set.mem_range_self y))

theorem act_le (w : Bool) (s : ℕ) (S : Finset (ι → ℕ))
    {f : (ι → UnitAddCircle) → ℂ} (hf : Integrable f (torusMeasure ι))
    {A : ℝ} (hb : ∀ᵐ y ∂torusMeasure ι, ‖f y‖ ≤ A) (x : ι → UnitAddCircle) :
    ‖act w s S f x‖ ≤ (∫ y, ‖poly w s S y‖ ∂torusMeasure ι) * A := by
  unfold act
  apply (norm_integral_le_integral_norm _).trans
  have hneg : (torusMeasure ι).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  rw [← integral_sub_left_eq_self (fun y => ‖poly w s S y‖) (torusMeasure ι) x,
    ← integral_mul_const]
  have hc : Continuous (fun y => ‖poly w s S (x-y)‖ * A) :=
    ((poly_continuous _ _ _).comp (continuous_const.sub continuous_id)).norm.mul continuous_const
  refine integral_mono_ae (poly_integrable w s S hf x).norm
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  filter_upwards [hb] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem act_indicator (w : Bool) (s : ℕ) (S : Finset (ι → ℕ))
    (f : (ι → UnitAddCircle) → ℂ) {E : Set (ι → UnitAddCircle)} (hE : MeasurableSet E) :
    act w s S (E.indicator f) =
      fun x => ∫ y in E, poly w s S (x-y) * f y ∂torusMeasure ι := by
  funext x
  rw [act, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ E <;> simp [h]

variable [DecidableEq ι]

theorem act_eq_multiplier (w : Bool) (s : ℕ) {n : ℕ} {S : Finset (ι → ℕ)}
    (hS : S ⊆ simplex ι n) {f : (ι → UnitAddCircle) → ℂ} (hf : Integrable f (torusMeasure ι)) :
    act w s S f = Energy.multiplier (Energy.spectrum ι (extent (Fintype.card ι) s n))
      (coeffs w s S) f := by
  funext x
  let T := Energy.spectrum ι (extent (Fintype.card ι) s n)
  have he (y : ι → UnitAddCircle) : poly w s S (x-y) * f y =
      ∑ k ∈ T, (coeffs w s S k : ℂ) * mFourier k x * (f y * conj (mFourier k y)) := by
    rw [← poly_expansion w hS, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mode_sub]
    ring
  unfold act
  simp_rw [he]
  rw [integral_finsetSum T fun k _ => (Energy.integrable_coeff hf k).const_mul _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, Energy.coeff]
  ring


theorem act_continuous (w : Bool) (s : ℕ) {n : ℕ} {S : Finset (ι → ℕ)}
    (hS : S ⊆ simplex ι n) {f : (ι → UnitAddCircle) → ℂ} (hf : Integrable f (torusMeasure ι)) :
    Continuous (act w s S f) := by
  rw [act_eq_multiplier w s hS hf]
  exact Energy.multiplier_continuous _ _ _

theorem out_coeff {N : ℕ} {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N)
    {k : ι → ℤ} (hk : k ∉ Energy.spectrum ι N) : Energy.coeff f k = 0 := by
  conv_lhs => arg 1; rw [Energy.reconstruction hf]
  rw [Energy.coeff_sum _ _ (fun j _ => Energy.projection_term_continuous _ _) k]
  refine sum_eq_zero fun j hj => ?_
  rw [Energy.coeff_smul, Energy.coeff_mode]
  have hn : j ≠ k := fun h => hk (h ▸ hj)
  simp [hn]

theorem reproduce (w : Bool) {s N : ℕ} (hs : 1 ≤ s)
    {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N) :
    act w s (simplex ι (depth (Fintype.card ι) N s)) f = f := by
  let n := depth (Fintype.card ι) N s
  have sub : Energy.spectrum ι N ⊆ Energy.spectrum ι (extent (Fintype.card ι) s n) := by
    intro k hk
    have hc := Energy.mem_spectrum.mp hk
    have hn : ∃ j ∈ simplex ι n, signature w s j k ≠ 0 := by
      by_contra! h
      have hh := coeffs_low w hs hc
      unfold coeffs at hh
      rw [sum_eq_zero h] at hh
      exact zero_ne_one hh
    obtain ⟨j,hj,h⟩ := hn
    exact Energy.mem_spectrum.mpr (signature_support w (mem_simplex.mp hj) h)
  rw [act_eq_multiplier w s (subset_refl _) ((Energy.cross_continuous hf).integrable_of_hasCompactSupport
    (.of_compactSpace _)), Energy.multiplier_eq_sum]
  conv_rhs => rw [Energy.reconstruction hf]
  rw [← sum_subset sub]
  · refine sum_congr rfl fun k hk => ?_
    rw [coeffs_low w hs (Energy.mem_spectrum.mp hk), Complex.ofReal_one, one_mul]
  · intro k _ h
    rw [out_coeff hf h, mul_zero, zero_smul]


def normConstant (d : ℕ) : ℝ := ((d:ℝ)+1)^(d-1) * 88^d + 22528^d

theorem normConstant_ge (d : ℕ) : 22528^d ≤ normConstant d := by
  unfold normConstant
  exact le_add_of_nonneg_left (by positivity)

theorem one_le_normConstant (d : ℕ) : 1 ≤ normConstant d :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 22528)).trans (normConstant_ge d)

theorem integral_depth [Nonempty ι] (w : Bool) (N s : ℕ) :
    (∫ x, ‖poly w s (simplex ι (depth (Fintype.card ι) N s)) x‖ ∂torusMeasure ι) ≤
      normConstant (Fintype.card ι) *
        (1 + (Nat.log 2 N : ℝ) / s) ^ (Fintype.card ι - 1) := by
  let d := Fintype.card ι
  have hh : (depth d N s : ℝ)+1 ≤ ((d:ℝ)+1) * (1 + (Nat.log 2 N : ℝ)/s) := by
    rw [depth, Nat.cast_add]
    linarith [Nat.cast_div_le (α := ℝ) (m := Nat.log 2 N) (n := s),
      show 0 ≤ (d:ℝ)*((Nat.log 2 N : ℝ)/s) by positivity]
  apply (poly_integral w s _).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh (d-1))
    (by positivity : 0 ≤ (88:ℝ)^d)).trans
  rw [mul_pow, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

theorem bound_depth {s N : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) (x : ι → UnitAddCircle) :
    ‖poly true s (simplex ι (depth (Fintype.card ι) N s)) x‖ ≤
      normConstant (Fintype.card ι) * N * 2^(Fintype.card ι * s) := by
  have h : (2:ℝ)^(s*depth (Fintype.card ι) N s) ≤ N * 2^(Fintype.card ι*s) := by
    exact_mod_cast depth_upper hN (Fintype.card ι) s
  rw [mul_assoc]
  exact (poly_bound hs (subset_refl _) x).trans
    (mul_le_mul (normConstant_ge _) h (by positivity) (zero_le_one.trans (one_le_normConstant _)))

omit [DecidableEq ι] in
theorem reproduces (ι : Type) [Fintype ι] [Nonempty ι] :
    Reproduces ι (normConstant (Fintype.card ι)) := by
  classical
  intro N hN s hs
  refine ⟨_, poly_continuous _ _ _, integral_depth true N s, bound_depth hN hs, ?_⟩
  intro f hf x
  exact congrFun (reproduce true hs hf) x

end HyperbolicCross.Kernel
