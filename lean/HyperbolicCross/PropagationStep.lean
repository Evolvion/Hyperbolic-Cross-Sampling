import HyperbolicCross.Propagation

/-!
# Scalar Remez estimates and the dimension step

Quantitative constants for the mean-square induction. In the application,
the scalar functions are squared absolute values of univariate Fourier
coefficients. The supremum Remez bound on a circle is an explicit hypothesis.
-/

open Finset MeasureTheory
noncomputable section
namespace HyperbolicCross
namespace Propagation

/-! ## A uniform constant for the dimension step -/

variable {C P A M G : ℝ}

/-- A choice of the layer width depending only on the two analytic constants. -/
def threshold (C P : ℝ) :=
  ((1 - Real.sqrt (1/2)) / (2 * (C + 1) * (P + 1)))^2

theorem threshold_pos (hc : 0 ≤ C) (hP : 0 ≤ P) : 0 < threshold C P := by
  have h : Real.sqrt (1/2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hd : 0 < 1 - Real.sqrt (1/2) := sub_pos.mpr h
  unfold threshold
  positivity

theorem threshold_small (hc : 0 ≤ C) (hP : 0 ≤ P) :
    2 * (C + 1) * (P * Real.sqrt (threshold C P)) ≤ 1 - Real.sqrt (1/2) := by
  have h : Real.sqrt (1/2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hd := sub_nonneg.mpr h
  have hden : 0 < 2 * (C + 1) * (P + 1) := by positivity
  unfold threshold
  rw [Real.sqrt_sq (div_nonneg hd hden.le), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      (show 0 ≤ 2 * (C+1) by positivity)) (div_nonneg hd hden.le)).trans ?_
  rw [mul_div_cancel₀ _ hden.ne']

/-- A single constant dominating both the prefactor and exponential rate. -/
def stepConstant (C P A : ℝ) :=
  1 + (2*C*A + 4*C) + (3*C / threshold C P + 16*A)

theorem stepConstant_pos (hc : 0 ≤ C) (hP : 0 ≤ P) (hA : 0 ≤ A) :
    0 < stepConstant C P A := by
  have hs := threshold_pos hc hP
  unfold stepConstant
  positivity


theorem normalize_step (hc : 0 ≤ C) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hG : 0 ≤ G) :
    Real.exp (C * (2*M / threshold C P)) *
      (2 * (C * Real.exp (C * (M / threshold C P)) * (A * Real.exp (A * (16*M)) * G)) +
        4 * C * G) ≤ stepConstant C P A * Real.exp (stepConstant C P A * M) * G := by
  let σ := threshold C P
  let K := stepConstant C P A
  have hs : 0 < σ := threshold_pos hc hP
  have hK : 2*C*A + 4*C ≤ K := by
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_add_of_nonneg_right (show 0 ≤ 3*C/σ + 16*A by positivity))
  have hexp : C * (2*M/σ) + C * (M/σ) + A * (16*M) ≤ K * M := by
    calc
      _ = (3*C/σ + 16*A) * M := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (show 0 ≤ 1 + (2*C*A + 4*C) by positivity)) hM
  have hexp' : C * (2*M/σ) ≤ K * M :=
    (le_add_of_nonneg_right (show 0 ≤ C * (M/σ) by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hexp)
  calc
    _ = (2*C*A * Real.exp (C * (2*M/σ) + C * (M/σ) + A * (16*M)) +
        4*C * Real.exp (C * (2*M/σ))) * G := by
      unfold σ
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ (2*C*A + 4*C) * Real.exp (K*M) * G := by
      rw [add_mul _ _ (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp') (by positivity))) hG
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) hG

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {τ obs : Ω → ℝ} {d g : ℕ → Ω → ℝ} {n : ℕ}

/-- The dimension step in the same form as its induction hypothesis.
One can use any global cutoff a for the lower-dimensional estimate satisfying
16M ≤ a. In the application a = N δ and M = N b. -/
theorem dimension_step [IsFiniteMeasure μ] {a : ℝ}
    (hτ : Measurable τ) (hi : Integrable τ μ) (hp : ∀ y, 0 ≤ τ y)
    (hc : 0 ≤ C) (hP : 0 ≤ P) (hA : 0 ≤ A) (ha : 16 * (∫ v, τ v ∂μ) ≤ a)
    (hdi : ∀ i, Integrable (d i) μ) (hd : ∀ i y, 0 ≤ d i y)
    (hgi : ∀ i, Integrable (g i) μ) (hg : ∀ i y, 0 ≤ g i y)
    (hoi : Integrable obs μ) (ho : ∀ y, 0 ≤ obs y)
    (hobs : ∀ y, ∑ i ∈ range n, g i y ≤ obs y)
    (hbase : ∀ y, τ y ≤ a → ∑ i ∈ range n, d i y ≤ A * Real.exp (A * τ y) * obs y)
    (hproj : ∀ j < n, ∀ y, d j y ≤ 2 * g j y + P * Real.sqrt (τ y / 2^j) *
      (∑ i ∈ range n, d i y))
    (hprop : ∀ j < n, ∀ Y : Set Ω, MeasurableSet Y → μ.real Y ≤ 1 / 16 →
      (∫ y, d j y ∂μ) ≤ C * Real.exp (C * (2^j * μ.real Y)) *
        (∫ y in Yᶜ, d j y ∂μ)) :
    (∫ y, ∑ j ∈ range n, d j y ∂μ) ≤
      stepConstant C P A * Real.exp (stepConstant C P A * (∫ y, τ y ∂μ)) *
        (∫ y, obs y ∂μ) := by
  let B := A * Real.exp (A * (16 * (∫ v, τ v ∂μ)))
  have hb : ∀ y, τ y ≤ 16 * (∫ v, τ v ∂μ) → ∑ i ∈ range n, d i y ≤ B * obs y := by
    intro y hy
    refine (hbase y (hy.trans ha)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hA)) hA) (ho y)
  exact (integrated_propagation (threshold_pos hc hP) hτ hi hp hc hP
    (mul_nonneg hA (Real.exp_pos _).le) (threshold_small hc hP)
    hdi hd hgi hg hoi ho hobs hb hproj hprop).trans
    (normalize_step hc hP hA (integral_nonneg hp) (integral_nonneg ho))


/-! ## From supremum Remez to mean-square propagation -/

variable {m R : ℝ} {f : Ω → ℝ} {Y : Set Ω}

/-- An exponential Remez estimate for the nonnegative energy f = ‖v‖². -/
def supRemez (μ : Measure Ω) (m R : ℝ) (f : Ω → ℝ) : Prop :=
  ∀ F : Set Ω, MeasurableSet F → μ.real F ≤ 1/8 →
    ∀ u : ℝ, 0 ≤ u → (∀ y ∈ Fᶜ, f y ≤ u) →
      ∀ y, f y ≤ Real.exp (R * (m * μ.real F)) * u

/-- An admissible coefficient in both positions of the mean-square estimate. -/
def scalarConstant (R : ℝ) := 1 + R + 16 * Real.exp (R/16)

theorem scalarConstant_pos (hR : 0 ≤ R) : 0 < scalarConstant R := by
  unfold scalarConstant
  positivity

theorem scalar_factor {s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) :
    16 * s * Real.exp (R * (s + 1/16)) + 1 ≤
      scalarConstant R * Real.exp (scalarConstant R * s) := by
  have hK : 1 + R ≤ scalarConstant R := le_add_of_nonneg_right (by positivity)
  have he := Real.one_le_exp (mul_nonneg (scalarConstant_pos hR).le hs)
  calc
    _ ≤ 16 * Real.exp s * Real.exp (R * (s + 1/16)) + Real.exp (scalarConstant R * s) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp s]) (by norm_num)) (Real.exp_pos _).le) he
    _ = 16 * Real.exp (R/16) * Real.exp ((1 + R) * s) + Real.exp (scalarConstant R * s) := by
      rw [mul_assoc, mul_assoc (16:ℝ), ← Real.exp_add, ← Real.exp_add]
      congr 3
      ring
    _ ≤ 16 * Real.exp (R/16) * Real.exp (scalarConstant R * s) +
        Real.exp (scalarConstant R * s) :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hs)) (by positivity)) _
    _ ≤ _ := by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by unfold scalarConstant; linarith) (Real.exp_pos _).le

/-- The extra high-value set costs at most 1/16 in bandwidth times measure.
The comparison level t may be any strict upper bound on the outside energy. -/
theorem discarded_mass [IsFiniteMeasure μ] {t : ℝ}
    (hmf : Measurable f) (hi : Integrable f μ)
    (hp : ∀ y, 0 ≤ f y) (hY : MeasurableSet Y) (ht : (∫ y in Yᶜ, f y ∂μ) < t) :
    m * μ.real (Yᶜ ∩ {y | 16*m*t < f y}) ≤ 1/16 := by
  let H := Yᶜ ∩ {y | 16*m*t < f y}
  have hH : MeasurableSet H := hY.compl.inter (measurableSet_lt measurable_const hmf)
  have htpos : 0 < t := lt_of_le_of_lt (integral_nonneg hp) ht
  have hh : μ.real H * (16*m*t) ≤ t := calc
    _ = (∫ _ in H, 16*m*t ∂μ) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (∫ y in H, f y ∂μ) := setIntegral_mono_on (integrable_const _).integrableOn
      hi.integrableOn hH (fun _ hy ↦ (show 16*m*t < _ from hy.2).le)
    _ ≤ (∫ y in Yᶜ, f y ∂μ) := setIntegral_mono_set hi.integrableOn
      (Filter.Eventually.of_forall hp) (Filter.Eventually.of_forall fun _ hy ↦ hy.1)
    _ ≤ t := ht.le
  change m * μ.real H ≤ 1/16
  apply le_of_mul_le_mul_right _ htpos
  linarith


/-- Integrating the supremum bound only on the original missing set costs
a factor proportional to m times its measure. The order argument using t
includes the case of zero outside energy without dividing by that energy. -/
theorem scalar_propagation [IsFiniteMeasure μ]
    (hm : 1 ≤ m) (hR : 0 ≤ R) (hmf : Measurable f) (hi : Integrable f μ)
    (hp : ∀ y, 0 ≤ f y) (hsup : supRemez μ m R f)
    (hY : MeasurableSet Y) (ha : μ.real Y ≤ 1/16) :
    (∫ y, f y ∂μ) ≤ scalarConstant R * Real.exp (scalarConstant R * (m * μ.real Y)) *
      (∫ y in Yᶜ, f y ∂μ) := by
  have hm0 : 0 ≤ m := by linarith
  have hK := scalarConstant_pos hR
  apply (div_le_iff₀' (by positivity)).mp
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ (div_le_iff₀' (by positivity)).mpr ?_
  have htpos : 0 < t := lt_of_le_of_lt (integral_nonneg hp) ht
  let H := Yᶜ ∩ {y | 16*m*t < f y}
  have hH : MeasurableSet H := hY.compl.inter (measurableSet_lt measurable_const hmf)
  have hmass : m * μ.real H ≤ 1/16 := discarded_mass hmf hi hp hY ht
  have hsmall : μ.real (Y ∪ H) ≤ 1/8 := by
    have hh := le_mul_of_one_le_left (measureReal_nonneg (μ := μ) (s := H)) hm
    linarith [measureReal_union_le (μ := μ) Y H]
  have hS : m * μ.real (Y ∪ H) ≤ m * μ.real Y + 1/16 := by
    refine (mul_le_mul_of_nonneg_left (measureReal_union_le Y H) hm0).trans ?_
    rw [mul_add]
    exact add_le_add_right hmass _
  have hlevel : ∀ y ∈ (Y ∪ H)ᶜ, f y ≤ 16*m*t := by
    intro y hy
    exact le_of_not_gt fun h ↦ hy (Or.inr ⟨fun hY' ↦ hy (Or.inl hY'), h⟩)
  have hglobal : ∀ y, f y ≤ Real.exp (R * (m * μ.real Y + 1/16)) * (16*m*t) := by
    intro y
    refine (hsup _ (hY.union hH) hsmall _ (by positivity) hlevel y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hR)) (by positivity)
  calc
    _ = (∫ y in Y, f y ∂μ) + (∫ y in Yᶜ, f y ∂μ) := (integral_add_compl hY hi).symm
    _ ≤ (∫ _ in Y, Real.exp (R * (m * μ.real Y + 1/16)) * (16*m*t) ∂μ) + t :=
      add_le_add (setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hY
        (fun y _ ↦ hglobal y)) ht.le
    _ = (16 * (m * μ.real Y) * Real.exp (R * (m * μ.real Y + 1/16)) + 1) * t := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (scalar_factor hR (mul_nonneg hm0 measureReal_nonneg)) htpos.le


/-- The factor 2 accounts for a row of degree at most 2^(j+1). -/
def rowConstant (R : ℝ) := 2 * scalarConstant R

theorem rowConstant_pos (hR : 0 ≤ R) : 0 < rowConstant R :=
  mul_pos (by norm_num) (scalarConstant_pos hR)

/-- Sum over the Fourier coefficients in a row. No dimension or cardinality
enters the resulting constant. -/
theorem row_of_supRemez [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι)
    (j : ℕ) {v : ι → Ω → ℝ} (hR : 0 ≤ R)
    (hmv : ∀ i ∈ s, Measurable (v i)) (hiv : ∀ i ∈ s, Integrable (v i) μ)
    (hpv : ∀ i ∈ s, ∀ y, 0 ≤ v i y)
    (hsup : ∀ i ∈ s, supRemez μ (2^(j+1)) R (v i))
    (hY : MeasurableSet Y) (ha : μ.real Y ≤ 1/16) :
    (∫ y, ∑ i ∈ s, v i y ∂μ) ≤ rowConstant R * Real.exp (rowConstant R * (2^j * μ.real Y)) *
      (∫ y in Yᶜ, ∑ i ∈ s, v i y ∂μ) := by
  rw [integral_finsetSum _ hiv,
    integral_finsetSum _ (fun i hi ↦ (hiv i hi).integrableOn), mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hm : 1 ≤ (2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
  refine (scalar_propagation hm hR (hmv i hi) (hiv i hi) (hpv i hi)
    (hsup i hi) hY ha).trans ?_
  have he : scalarConstant R * (2^(j+1) * μ.real Y) = rowConstant R * (2^j * μ.real Y) := by
    rw [pow_succ, rowConstant]
    ring
  rw [he]
  have hk : scalarConstant R ≤ rowConstant R := by
    unfold rowConstant
    linarith [scalarConstant_pos hR]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)
    (integral_nonneg (hpv i hi))


/-! ## Passing from the amplitude to the energy of a circle polynomial -/

/-- The amplitude bound is needed only for missing sets of measure at most
one eighth. Half this allowance is reserved for the Markov truncation. -/
def circleBound (μ : Measure Ω) (C : ℝ) (k : ℕ) (v : Ω → ℂ) : Prop :=
  ∀ Y : Set Ω, MeasurableSet Y → μ.real Y ≤ 1/8 →
    ∀ c : ℝ, 0 ≤ c → (∀ y ∈ Yᶜ, ‖v y‖ ≤ c) →
      ∀ y, ‖v y‖ ≤ Real.exp (C * ((k:ℝ) * μ.real Y)) * c

theorem energy_of_circleBound {k : ℕ} {v : Ω → ℂ}
    (h : circleBound μ C k v) :
    supRemez μ k (2*C) (fun y ↦ ‖v y‖^2) := by
  intro F hF ha u hu hlevel y
  have hroot : ∀ x ∈ Fᶜ, ‖v x‖ ≤ Real.sqrt u := by
    intro x hx
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hlevel x hx)
  have hc := h F hF ha (Real.sqrt u) (Real.sqrt_nonneg _) hroot y
  refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hu, sq, ← Real.exp_add, ← two_mul, mul_assoc]

/-- A full row, starting with the circle estimate for its individual coefficients. -/
theorem circle_row [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι)
    (j : ℕ) {v : ι → Ω → ℂ} (hc : 0 < C) (hmv : ∀ i ∈ s, Measurable (v i))
    (hiv : ∀ i ∈ s, Integrable (fun y ↦ ‖v i y‖^2) μ)
    (hsup : ∀ i ∈ s, circleBound μ C (2^(j+1)) (v i))
    (hY : MeasurableSet Y) (ha : μ.real Y ≤ 1/16) :
    (∫ y, ∑ i ∈ s, ‖v i y‖^2 ∂μ) ≤
      rowConstant (2*C) * Real.exp (rowConstant (2*C) * (2^j * μ.real Y)) *
        (∫ y in Yᶜ, ∑ i ∈ s, ‖v i y‖^2 ∂μ) := by
  refine row_of_supRemez s j (v := fun i y ↦ ‖v i y‖^2) (by positivity : 0 ≤ 2*C)
    (fun i hi ↦ (hmv i hi).norm.pow_const 2) hiv (fun i _ _ ↦ sq_nonneg _) ?_ hY ha
  intro i hi
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using energy_of_circleBound (hsup i hi)

/-- Energy of the j-th group of univariate coefficients. -/
def rowEnergy {ι : Type*} (s : ℕ → Finset ι) (v : ℕ → ι → Ω → ℂ) (j : ℕ) (y : Ω) :=
  ∑ i ∈ s j, ‖v j i y‖^2

/-- Direct dimension step from finite groups of coefficients with the small-set
circle estimate. The remaining analytic inputs are the bound on projected
observations, the induction hypothesis, and the projected missing-energy bound. -/
theorem dimension_step_of_circle [IsFiniteMeasure μ] {a : ℝ} {ι : Type*}
    (s : ℕ → Finset ι) (v : ℕ → ι → Ω → ℂ)
    (hτ : Measurable τ) (hi : Integrable τ μ) (hp : ∀ y, 0 ≤ τ y)
    (hc : 0 < C) (hP : 0 ≤ P) (hA : 0 ≤ A) (ha : 16 * (∫ y, τ y ∂μ) ≤ a)
    (hmv : ∀ j < n, ∀ i ∈ s j, Measurable (v j i))
    (hiv : ∀ j, ∀ i ∈ s j, Integrable (fun y ↦ ‖v j i y‖^2) μ)
    (hsup : ∀ j < n, ∀ i ∈ s j, circleBound μ C (2^(j+1)) (v j i))
    (hgi : ∀ i, Integrable (g i) μ) (hg : ∀ i y, 0 ≤ g i y)
    (hoi : Integrable obs μ) (ho : ∀ y, 0 ≤ obs y)
    (hobs : ∀ y, ∑ i ∈ range n, g i y ≤ obs y)
    (hbase : ∀ y, τ y ≤ a →
      ∑ i ∈ range n, rowEnergy s v i y ≤ A * Real.exp (A * τ y) * obs y)
    (hproj : ∀ j < n, ∀ y, rowEnergy s v j y ≤
      2 * g j y + P * Real.sqrt (τ y / 2^j) * (∑ i ∈ range n, rowEnergy s v i y)) :
    (∫ y, ∑ j ∈ range n, rowEnergy s v j y ∂μ) ≤
      stepConstant (rowConstant (2*C)) P A *
        Real.exp (stepConstant (rowConstant (2*C)) P A * (∫ y, τ y ∂μ)) *
        (∫ y, obs y ∂μ) := by
  have he : ∀ i, Integrable (rowEnergy s v i) μ :=
    fun i ↦ integrable_finsetSum _ (hiv i)
  have he0 : ∀ i y, 0 ≤ rowEnergy s v i y :=
    fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  exact dimension_step hτ hi hp (rowConstant_pos (by positivity : 0 ≤ 2*C)).le hP hA ha
    he he0 hgi hg hoi ho hobs hbase hproj
    (fun j hj _ hY ha' ↦ circle_row (s j) j hc (hmv j hj) (hiv j) (hsup j hj) hY ha')

end Propagation
end HyperbolicCross

