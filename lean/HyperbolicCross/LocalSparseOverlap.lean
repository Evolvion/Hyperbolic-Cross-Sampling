import HyperbolicCross.KernelSimplex
import HyperbolicCross.LocalDefs
import HyperbolicCross.Sparse
import HyperbolicCross.Greedy

/-!
# Local overlap and sparse weights

A product of translated Fejér peaks is dominated by a single translated peak
at the coordinatewise maximum of the two shapes. The centre of that peak
may come from a different translate along each coordinate. This gives
exponential decay of the first moment of every sparse summand.
-/

open MeasureTheory UnitAddTorus Finset
noncomputable section
namespace HyperbolicCross.Kernel

variable {d n p : ℕ} {l A M b : ℝ} {S : Set (Fin d → UnitAddCircle)}
  {f : (Fin d → UnitAddCircle) → ℂ} {a j : Fin d → ℕ}

/-- Overlap at unrelated centres, with a fourth power on the second peak. -/
theorem bump_overlap_fourth (a c : Fin d → ℕ) (z y : Fin d → UnitAddCircle) :
    (∫ x, bump a z x * bump c x y ^ 4 ∂torusMeasure (Fin d)) ≤
      (scale (fun i ↦ max (a i) (c i)))⁻¹ := by
  let u (i : Fin d) := if a i ≤ c i then y i else z i
  rw [← bump_mean _ u]
  simp_rw [bump_comm c _ y]
  refine integral_mono (((bump_continuous a z).mul ((bump_continuous c y).pow 4)
    ).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((bump_continuous _ u).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro x
  refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one
    (bump_nonneg c y x) (bump_le_one _ _ _) (by decide : 4 ≠ 0)) (bump_nonneg a z x)).trans ?_
  simp only [bump, atom, Pi.sub_apply, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ ↦ mul_nonneg (peak_nonneg _ _) (peak_nonneg _ _)) ?_
  intro i _
  by_cases h : a i ≤ c i
  · rw [max_eq_right h, show u i = y i from ite_eq_left h]
    exact mul_le_of_le_one_left (peak_nonneg _ _) (peak_le_one _ _)
  · rw [max_eq_left (le_of_not_ge h), show u i = z i from ite_eq_right h]
    exact mul_le_of_le_one_right (peak_nonneg _ _) (peak_le_one _ _)

/-- Both shapes need only lie in the simplex. The density may be taken at
any coordinatewise lower shape, even when the gap is charged at the original one. -/
theorem scale_overlap_gap (ha : a ∈ simplex (Fin d) n) (hj : j ∈ simplex (Fin d) n)
    {c : Fin d → ℕ} (hc : c ≤ j) :
    scale c * (scale a * (scale (fun i ↦ max (a i) (c i)))⁻¹) ≤
      (2:ℝ)^(4*n) * (1/2:ℝ) ^ Packing.gap a j := by
  have hex : 4 * (∑ i, c i) + 4 * (∑ i, a i) + Packing.gap a j ≤
      4*n + 4 * (∑ i, max (a i) (c i)) := by
    calc
      _ ≤ 2 * (∑ i, a i) + 2 * (∑ i, j i) + 4 * (∑ i, max (a i) (c i)) := by
        simp only [Packing.gap, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        have hci : c i ≤ j i := hc i
        unfold levelGap
        rcases le_total (a i) (c i) with h | h
        · rw [max_eq_right h]
          omega
        · rw [max_eq_left h]
          omega
      _ ≤ _ := by
        have := mem_simplex.mp ha
        have := mem_simplex.mp hj
        omega
  rw [← mul_assoc, one_div, inv_pow, mul_inv_le_iff₀ (scale_pos _),
    mul_right_comm, le_mul_inv_iff₀ (by positivity)]
  simp only [scale, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hex


/-- The soft density of a set at one shape and centre. -/
def sparseWeight (S : Set (Fin d → UnitAddCircle)) (c : Fin d → ℕ)
    (x : Fin d → UnitAddCircle) :=
  scale c * (∫ y in S, bump c x y ^ 4 ∂torusMeasure (Fin d))

private theorem bump_fourth_joint (c : Fin d → ℕ) :
    Continuous (Function.uncurry (fun x y ↦ bump c x y ^ 4)) :=
  ((atom_continuous _).comp (continuous_fst.sub continuous_snd)).pow 4

theorem sparseWeight_measurable (S : Set (Fin d → UnitAddCircle)) (c : Fin d → ℕ) :
    Measurable (sparseWeight S c) :=
  measurable_const.mul (bump_fourth_joint c).stronglyMeasurable.integral_prod_right.measurable

theorem sparseWeight_nonneg (S : Set (Fin d → UnitAddCircle)) (c : Fin d → ℕ)
    (x : Fin d → UnitAddCircle) : 0 ≤ sparseWeight S c x :=
  mul_nonneg (scale_pos _).le (integral_nonneg (fun _ ↦ pow_nonneg (bump_nonneg _ _ _) _))

/-- Fubini transfers the geometric overlap estimate to the local measure. -/
theorem sparseWeight_mean (hS : MeasurableSet S) (a c : Fin d → ℕ)
    (z : Fin d → UnitAddCircle) :
    (∫ x, sparseWeight S c x ∂localMeasure a z) ≤
      (torusMeasure (Fin d)).real S *
        (scale c * (scale a * (scale (fun i ↦ max (a i) (c i)))⁻¹)) := by
  have hi : Integrable (Function.uncurry (fun x y ↦ bump c x y ^ 4))
      ((localMeasure a z).prod ((torusMeasure (Fin d)).restrict S)) :=
    (bump_fourth_joint c).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold sparseWeight
  rw [integral_const_mul, integral_integral_swap hi, ← mul_assoc, mul_comm _ (scale c),
    mul_assoc, ← smul_eq_mul ((torusMeasure (Fin d)).real S), ← setIntegral_const]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hi.integral_prod_right
    (integrable_const _) hS ?_) (scale_pos _).le
  intro y _
  rw [localMeasure_integral]
  exact mul_le_mul_of_nonneg_left (bump_overlap_fourth a c z y) (scale_pos _).le

theorem sparseWeight_average (hS : MeasurableSet S)
    (hSb : (torusMeasure (Fin d)).real S ≤ b) (hb : (2:ℝ)^(4*n)*b ≤ A)
    (ha : a ∈ simplex (Fin d) n) (hj : j ∈ simplex (Fin d) n)
    {c : Fin d → ℕ} (hc : c ≤ j) (z : Fin d → UnitAddCircle) :
    Sparse.average (localMeasure a z) Set.univ (sparseWeight S c) ≤
      A * (1/2:ℝ) ^ Packing.gap a j := by
  rw [Sparse.average, Measure.restrict_univ, show (localMeasure a z).real Set.univ = 1 by
    simp [Measure.real], div_one]
  refine (sparseWeight_mean hS a c z).trans ?_
  calc
    _ ≤ b * ((2:ℝ)^(4*n) * (1/2:ℝ) ^ Packing.gap a j) := by
      exact mul_le_mul hSb (scale_overlap_gap ha hj hc)
        (by unfold scale; positivity) (measureReal_nonneg.trans hSb)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm b]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

end HyperbolicCross.Kernel
