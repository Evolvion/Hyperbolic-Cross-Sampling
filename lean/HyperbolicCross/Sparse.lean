import HyperbolicCross.Packing
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm


/-!
# Sparse local moments

A pointwise bound supplies p−1 factors of each term. Interpolating the
remaining average against the geometric overlap estimate yields a geometric
row in the space of shapes. Minkowski's inequality sums the resulting local
norms with no dependence on the number of shapes.
-/

open Finset MeasureTheory
noncomputable section
namespace HyperbolicCross
namespace Sparse

variable {Ω F ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] {μ : Measure Ω}
variable {R : Set Ω} {p M u v θ : ℝ} {g : Ω → F}

/-- Average with respect to the normalized restriction to R. -/
def average (μ : Measure Ω) (R : Set Ω) (f : Ω → ℝ) :=
  (∫ x in R, f x ∂μ) / μ.real R

/-- Normalized local Lᵖ norm, written explicitly as a moment. -/
def moment (μ : Measure Ω) (R : Set Ω) (p : ℝ) (g : Ω → F) :=
  (average μ R (fun x ↦ ‖g x‖^p)) ^ p⁻¹

theorem moment_eq (hp : 0 < p) (hg : AEStronglyMeasurable g (μ.restrict R)) :
    moment μ R p g = lpNorm g (ENNReal.ofReal p) (μ.restrict R) / (μ.real R)^p⁻¹ := by
  rw [moment, average, Real.div_rpow (integral_nonneg (fun _ ↦ by positivity)) measureReal_nonneg,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp.le]

/-- Minkowski on the restricted measure, including an arbitrary common factor
and a norm-valued output dominated only on R. -/
theorem dominated_sum {s : Finset ι} {f : ι → Ω → ℝ}
    (hR : MeasurableSet R) (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) (μ.restrict R))
    (hg : AEStronglyMeasurable g (μ.restrict R))
    (hdom : ∀ x ∈ R, ‖g x‖ ≤ M * (∑ i ∈ s, f i x)) :
    moment μ R p g ≤ M * ∑ i ∈ s, moment μ R p (f i) := by
  have hp0 : 0 < p := by linarith
  let ν := μ.restrict R
  let w := ENNReal.ofReal p
  have hsum : MemLp (∑ i ∈ s, f i) w ν := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum s hf
  have hscale : MemLp (M • (∑ i ∈ s, f i)) w ν := hsum.const_mul M
  have hbound : lpNorm g w ν ≤ lpNorm (M • (∑ i ∈ s, f i)) w ν := by
    refine ENNReal.toReal_mono hscale.eLpNorm_ne_top (eLpNorm_mono_ae_real hg ?_)
    refine ae_restrict_of_forall_mem hR fun x hx ↦ ?_
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hdom x hx
  rw [moment_eq hp0 hg, mul_sum]
  calc
    _ ≤ (M * ∑ i ∈ s, lpNorm (f i) w ν) / (μ.real R)^p⁻¹ := by
      refine div_le_div_of_nonneg_right (hbound.trans ?_) (by positivity)
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left (lpNorm_sum_le hf (ENNReal.one_le_ofReal.mpr hp)) hM
    _ = _ := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [moment_eq hp0 (hf i hi).aestronglyMeasurable, mul_div_assoc]


/-- Convert the p-th moment interpolation into the two exponents on the norm. -/
theorem root_interpolation (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (θ : ℝ) :
    (u^(p-1) * (u * (v/u)^θ))^p⁻¹ = u^(1-θ/p) * v^(θ/p) := by
  rw [← mul_assoc, ← Real.rpow_add_one hu.ne', sub_add_cancel,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv hu.le hp.ne',
    ← Real.rpow_mul (by positivity), ← div_eq_mul_inv, Real.div_rpow hv.le hu.le,
    Real.rpow_sub hu, Real.rpow_one]
  ring

variable {f : Ω → ℝ}

theorem memLp_bounded [IsFiniteMeasure μ] (hR : MeasurableSet R) (hm : Measurable f)
    (hf : ∀ x ∈ R, 0 ≤ f x) (hb : ∀ x ∈ R, f x ≤ u) (p : ℝ) :
    MemLp f (ENNReal.ofReal p) (μ.restrict R) := by
  refine MemLp.of_bound hm.aestronglyMeasurable u
    (ae_restrict_of_forall_mem hR fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (hf x hx)]
  exact hb x hx

/-- Use the pointwise upper bound for p−1 factors and leave one under the integral. -/
theorem average_power [IsFiniteMeasure μ] (hR : MeasurableSet R)
    (hp : 1 ≤ p) (hm : Measurable f) (hf : ∀ x ∈ R, 0 ≤ f x)
    (hb : ∀ x ∈ R, f x ≤ u) :
    average μ R (fun x ↦ ‖f x‖^p) ≤ u^(p-1) * average μ R f := by
  have hp0 : 0 < p := by linarith
  have hmem := memLp_bounded (μ := μ) hR hm hf hb p
  have hfi := hmem.integrable (ENNReal.one_le_ofReal.mpr hp)
  have hpi := hmem.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal hp0.le] at hpi
  unfold average
  rw [← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right
    (setIntegral_mono_on hpi (hfi.const_mul _) hR ?_) measureReal_nonneg
  intro x hx
  have hx0 := hf x hx
  rw [Real.norm_of_nonneg hx0]
  have h := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hx0 (hb x hx) (sub_nonneg.mpr hp)) hx0
  rwa [← Real.rpow_add_one' hx0 (by linarith), sub_add_cancel] at h

/-- Interpolation between a pointwise upper bound u and an average upper bound v.
The exponent θ is free throughout the interval (0,1]. -/
theorem single_moment [IsFiniteMeasure μ] (hR : MeasurableSet R) (hvol : 0 < μ.real R)
    (hp : 1 ≤ p) (hu : 0 < u) (hv : 0 < v) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hm : Measurable f) (hf : ∀ x ∈ R, 0 ≤ f x)
    (hb : ∀ x ∈ R, f x ≤ u) (ha : average μ R f ≤ v) :
    moment μ R p f ≤ u^(1-θ/p) * v^(θ/p) := by
  have hp0 : 0 < p := by linarith
  have hs : average μ R f ≤ u := by
    rw [average, div_le_iff₀ hvol, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on ((memLp_bounded hR hm hf hb p).integrable
      (ENNReal.one_le_ofReal.mpr hp)) (integrable_const _) hR hb
  have hs' : average μ R f ≤ u * (v/u) := by rwa [mul_div_cancel₀ _ hu.ne']
  have hi := Packing.interpolate hu.le (div_pos hv hu) hθ hθ' hs hs'
  rw [← root_interpolation hu hv hp0 θ, moment]
  refine Real.rpow_le_rpow ?_ ((average_power hR hp hm hf hb).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))) (by positivity)
  exact div_nonneg (integral_nonneg (fun _ ↦ by positivity)) hvol.le


variable {d : ℕ} {a : Fin d → ℕ} {s : Finset (Fin d → ℕ)}
variable {w : (Fin d → ℕ) → Ω → ℝ} {l A q : ℝ}

/-- The bound on a single shape, with the geometric factor pulled out. -/
theorem one_shape [IsFiniteMeasure μ] (hR : MeasurableSet R) (hvol : 0 < μ.real R)
    (hp : 1 ≤ p) (hl : 0 < l) (hA : 0 < A) (hq : 0 < q)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (k : ℕ)
    (hm : Measurable f) (hf : ∀ x ∈ R, 0 ≤ f x)
    (hb : ∀ x ∈ R, f x ≤ l) (ha : average μ R f ≤ A * q^k) :
    moment μ R p f ≤ l^(1-θ/p) * A^(θ/p) * (q^(θ/p))^k := by
  refine (single_moment hR hvol hp hl (by positivity) hθ hθ' hm hf hb ha).trans ?_
  rw [Real.mul_rpow hA.le (pow_nonneg hq.le k), ← Real.rpow_natCast_mul hq.le,
    mul_comm (k:ℝ) (θ/p), Real.rpow_mul_natCast hq.le, ← mul_assoc]

/-- Local sparse estimate on every finite set of shapes. The hypotheses on the
terms and their domination of g are required only on the indicated rectangle.
All real p ≥ 1 and all interpolation exponents 0 < θ ≤ 1 are admissible. -/
theorem sparse_moment [IsFiniteMeasure μ] (hR : MeasurableSet R) (hvol : 0 < μ.real R)
    (hp : 1 ≤ p) (hl : 0 < l) (hA : 0 < A) (hq : 0 < q) (hq' : q < 1)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hM : 0 ≤ M)
    (hm : ∀ j ∈ s, Measurable (w j)) (hf : ∀ j ∈ s, ∀ x ∈ R, 0 ≤ w j x)
    (hb : ∀ j ∈ s, ∀ x ∈ R, w j x ≤ l)
    (ha : ∀ j ∈ s, average μ R (w j) ≤ A * q ^ Packing.gap a j)
    (hg : AEStronglyMeasurable g (μ.restrict R))
    (hdom : ∀ x ∈ R, ‖g x‖ ≤ M * (∑ j ∈ s, w j x)) :
    moment μ R p g ≤ M * Packing.envelope d (q^(θ/p)) * l^(1-θ/p) * A^(θ/p) := by
  have hp0 : 0 < p := by linarith
  have hr := Real.rpow_lt_one hq.le hq' (div_pos hθ hp0)
  have hmem : ∀ j ∈ s, MemLp (w j) (ENNReal.ofReal p) (μ.restrict R) :=
    fun j hj ↦ memLp_bounded hR (hm j hj) (hf j hj) (hb j hj) p
  refine (dominated_sum hR hp hM hmem hg hdom).trans ?_
  calc
    _ ≤ M * ∑ j ∈ s, l^(1-θ/p) * A^(θ/p) * (q^(θ/p)) ^ Packing.gap a j := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦
        one_shape hR hvol hp hl hA hq hθ hθ' _ (hm j hj) (hf j hj) (hb j hj) (ha j hj)) hM
    _ ≤ M * (l^(1-θ/p) * A^(θ/p) * Packing.envelope d (q^(θ/p))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Packing.geometric_shapes (by positivity) hr a s)
          (by positivity)) hM
    _ = _ := by ring

/-- In particular, take g equal to the sum and θ equal to one half. -/
theorem sum_moment [IsFiniteMeasure μ] (hR : MeasurableSet R) (hvol : 0 < μ.real R)
    (hp : 1 ≤ p) (hl : 0 < l) (hA : 0 < A) (hq : 0 < q) (hq' : q < 1)
    (hm : ∀ j ∈ s, Measurable (w j)) (hf : ∀ j ∈ s, ∀ x ∈ R, 0 ≤ w j x)
    (hb : ∀ j ∈ s, ∀ x ∈ R, w j x ≤ l)
    (ha : ∀ j ∈ s, average μ R (w j) ≤ A * q ^ Packing.gap a j) :
    moment μ R p (fun x ↦ ∑ j ∈ s, w j x) ≤
      Packing.envelope d (q^(1/(2*p))) * l^(1-1/(2*p)) * A^(1/(2*p)) := by
  have hg : AEStronglyMeasurable (fun x ↦ ∑ j ∈ s, w j x) (μ.restrict R) :=
    (memLp_finsetSum s (fun j hj ↦ memLp_bounded hR (hm j hj) (hf j hj) (hb j hj) p)
      ).aestronglyMeasurable
  have hd : ∀ x ∈ R, ‖∑ j ∈ s, w j x‖ ≤ 1 * ∑ j ∈ s, w j x := by
    intro x hx
    rw [one_mul, Real.norm_of_nonneg (sum_nonneg fun j hj ↦ hf j hj x hx)]
  have he := sparse_moment hR hvol hp hl hA hq hq' (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by norm_num) hm hf hb ha hg hd
  rwa [one_mul, show (1:ℝ) / 2 / p = 1 / (2*p) by ring] at he


/-! ## The dyadic rectangle estimate -/

/-- The one-sided level loss controls half the full distance, as long as
the test rectangle has at least as large a total level as the summand. -/
theorem gap_le {j : Fin d → ℕ} (h : ∑ k, j k ≤ ∑ k, a k) :
    Packing.gap a j ≤ 2 * ∑ k, (a k - j k) := by
  have he : Packing.gap a j + (∑ k, a k) =
      2 * (∑ k, (a k - j k)) + ∑ k, j k := by
    rw [Packing.gap, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    unfold levelGap
    omega
  omega

theorem dyadic_decay {j : Fin d → ℕ} (h : ∑ k, j k ≤ ∑ k, a k) :
    ((2:ℝ)^(∑ k, (a k - j k)))⁻¹ ≤
      (1 / Real.sqrt 2) ^ Packing.gap a j := by
  have he := pow_le_pow_of_le_one (by positivity) Packing.dyadic_ratio_lt_one.le (gap_le h)
  rw [one_div]
  rwa [pow_mul, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), inv_pow] at he

theorem common_factor {C : ℝ} (hC : 0 < C) (hl : 0 < l) (hA : 0 < A) (t : ℝ) :
    (C*l)^(1-t) * (C*A)^t = C * l^(1-t) * A^t := by
  rw [Real.mul_rpow hC.le hl.le, Real.mul_rpow hC.le hA.le,
    mul_mul_mul_comm, ← Real.rpow_add hC, sub_add_cancel, Real.rpow_one]
  ring

/-- Application with the one-sided dyadic overlap bound, an arbitrary output
dominated by the sum, and a common kernel constant C. This uses exactly one
factor of C and allows any positive integer moment. -/
theorem dyadic_moment [IsFiniteMeasure μ] {n r : ℕ} {C : ℝ}
    (hR : MeasurableSet R) (hvol : 0 < μ.real R)
    (hr : 1 ≤ r) (hl : 0 < l) (hA : 0 < A) (hC : 0 < C) (hM : 0 ≤ M)
    (hlevel : ∑ k, a k = n) (hs : ∀ j ∈ s, ∑ k, j k ≤ n)
    (hm : ∀ j ∈ s, Measurable (w j)) (hf : ∀ j ∈ s, ∀ x ∈ R, 0 ≤ w j x)
    (hb : ∀ j ∈ s, ∀ x ∈ R, w j x ≤ C*l)
    (ha : ∀ j ∈ s, average μ R (w j) ≤ C*A * ((2:ℝ)^(∑ k, (a k - j k)))⁻¹)
    (hg : AEStronglyMeasurable g (μ.restrict R))
    (hdom : ∀ x ∈ R, ‖g x‖ ≤ M * (∑ j ∈ s, w j x)) :
    ((∫ x in R, ‖g x‖^r ∂μ) / μ.real R)^(1/(r:ℝ)) ≤
      M * C * Packing.envelope d ((1 / Real.sqrt 2)^(1/(2*(r:ℝ)))) *
        l^(1-1/(2*(r:ℝ))) * A^(1/(2*(r:ℝ))) := by
  have he : ∀ j ∈ s, average μ R (w j) ≤ C*A * (1 / Real.sqrt 2) ^ Packing.gap a j :=
    fun j hj ↦ (ha j hj).trans (mul_le_mul_of_nonneg_left
      (dyadic_decay ((hs j hj).trans_eq hlevel.symm)) (mul_pos hC hA).le)
  have ht := sparse_moment hR hvol (by exact_mod_cast hr : (1:ℝ) ≤ r)
    (mul_pos hC hl) (mul_pos hC hA) (by positivity) Packing.dyadic_ratio_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hM hm hf hb he hg hdom
  rw [show (1:ℝ) / 2 / r = 1 / (2*(r:ℝ)) by ring, mul_assoc (M * _),
    common_factor hC hl hA] at ht
  simp only [moment, average, Real.rpow_natCast] at ht
  rw [one_div (r:ℝ)]
  exact ht.trans (le_of_eq (by ring))

end Sparse
end HyperbolicCross

