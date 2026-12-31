import HyperbolicCross.Transfer
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slicing a Remez inequality on the torus

The sole univariate input is stated as a hypothesis. Haar invariance and
Fubini's theorem let us relax one coordinate at a time. At each step we
discard at most a fixed amount q of the available mass, so the same loss
can be used in every coordinate.
-/

open MeasureTheory AddCircle UnitAddTorus

noncomputable section

namespace HyperbolicCross

/-- Trigonometric polynomials of degree at most N on one unit circle. -/
def circleSpace (N : ℕ) : Submodule ℂ (UnitAddCircle → ℂ) :=
  Submodule.span ℂ {f | ∃ k : ℤ, k.natAbs ≤ N ∧ f = fun t => fourier k t}

/-- The univariate input, expressed for real polynomials on a measurable
observed set. This statement remains an explicit hypothesis below. -/
def CircleRemez (N : ℕ) : Prop :=
  ∀ f : UnitAddCircle → ℝ, (fun t => (f t : ℂ)) ∈ circleSpace N →
    ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ A : Set UnitAddCircle, MeasurableSet A →
      q ≤ haarAddCircle.real A → ∀ c : ℝ, 0 ≤ c →
        (∀ᵐ t ∂haarAddCircle, t ∈ A → |f t| ≤ c) →
          ∀ t, |f t| ≤ (4 / q) ^ (2 * N) * c

variable {ι : Type} [Fintype ι] {N : ℕ}

section Axis

variable [DecidableEq ι]

private def axis (i : ι) (t : UnitAddCircle) : ι → UnitAddCircle :=
  fun j => if j = i then t else 0

omit [Fintype ι] in
private theorem axis_measurable (i : ι) : Measurable (axis i) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · simp only [axis, ite_eq_left hj]
    exact measurable_id
  · simp only [axis, ite_eq_right hj]
    exact measurable_const

/-- Every coordinate line has bandwidth at most N, including translated lines. -/
private theorem axis_mem (i : ι) (x : ι → UnitAddCircle)
    {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N) :
    (fun t => f (axis i t + x)) ∈ circleSpace N := by
  have h := translate_mem x hf
  suffices hs : ∀ g ∈ crossSpace ι N, (fun t => g (axis i t)) ∈ circleSpace N from hs _ h
  intro g hg
  unfold crossSpace at hg
  induction hg using Submodule.span_induction with
  | mem g hmem =>
    rcases hmem with ⟨k, hk, rfl⟩
    have he : (fun t => mFourier k (axis i t)) = (fun t => fourier (k i) t) := by
      funext t
      simp only [mFourier, ContinuousMap.coe_mk]
      rw [Fintype.prod_eq_single i]
      · simp [axis]
      · intro j hj
        simp only [axis, ite_eq_right hj, fourier_eval_zero]
    rw [he]
    apply Submodule.subset_span
    refine ⟨k i, (le_max_right 1 _).trans (le_trans ?_ hk), rfl⟩
    exact Finset.single_le_prod (fun j _ => le_max_left 1 (k j).natAbs)
      (Finset.mem_univ i)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => exact Submodule.smul_mem _ a ha

/-- The mean observed fraction on a coordinate line is the observed mass.
A line with observed fraction below q contributes at most q to the mean. -/
private theorem good_lines (i : ι) {q : ℝ} (hq : 0 < q)
    {E : Set (ι → UnitAddCircle)} (hE : MeasurableSet E) :
    ∃ G : Set (ι → UnitAddCircle), MeasurableSet G ∧
      (torusMeasure ι).real E - q ≤ (torusMeasure ι).real G ∧
      ∀ x ∈ G, q ≤ haarAddCircle.real {t | axis i t + x ∈ E} := by
  let μ := torusMeasure ι
  let ν : Measure UnitAddCircle := haarAddCircle
  let S : Set ((ι → UnitAddCircle) × UnitAddCircle) := {p | axis i p.2 + p.1 ∈ E}
  have hS : MeasurableSet S := by
    exact hE.preimage (((axis_measurable i).comp measurable_snd).add measurable_fst)
  let g (x : ι → UnitAddCircle) := ν.real (Prod.mk x ⁻¹' S)
  have hg : Measurable g := (measurable_measure_prodMk_left hS).ennreal_toReal
  have hgi : Integrable g μ := Measure.integrable_measure_prodMk_left hS (by finiteness)
  have hmean : (∫ x, g x ∂μ) = μ.real E := by
    unfold g
    simp only [measureReal_def]
    rw [integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _)),
      ← Measure.prod_apply hS, Measure.prod_apply_symm hS]
    have he (t : UnitAddCircle) : μ ((fun x => (x, t)) ⁻¹' S) = μ E :=
      measure_preimage_add μ (axis i t) E
    simp_rw [he]
    rw [lintegral_const, measure_univ, mul_one]
  let G := {x | q ≤ g x}
  have hG : MeasurableSet G := measurableSet_le measurable_const hg
  have hb (x) : g x ≤ q + G.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      exact (show g x ≤ 1 from measureReal_le_one).trans (by linarith)
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact le_of_not_ge hx
  have hi : Integrable (G.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hG
  have hi' : Integrable (fun _ => q) μ := integrable_const _
  have hmass := integral_mono hgi (hi'.add hi) hb
  rw [hmean, integral_add' hi' hi, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hG, smul_eq_mul, mul_one] at hmass
  exact ⟨G, hG, by change μ.real E - q ≤ μ.real G; linarith, fun _ hx => hx⟩

/-- Relax the coordinates in s. The remaining set of base points has lost
at most q units of measure per relaxed coordinate. -/
private theorem relax_axes (hR : CircleRemez N)
    {f : (ι → UnitAddCircle) → ℝ} (hf : (fun x => (f x : ℂ)) ∈ crossSpace ι N)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) {E : Set (ι → UnitAddCircle)}
    (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x ∈ E, |f x| ≤ c)
    (s : Finset ι) :
    ∃ G : Set (ι → UnitAddCircle), MeasurableSet G ∧
      (torusMeasure ι).real E - (s.card : ℝ) * q ≤ (torusMeasure ι).real G ∧
      ∀ x ∈ G, ∀ y, (∀ j ∉ s, x j = y j) → |f y| ≤ ((4 / q) ^ (2 * N)) ^ s.card * c := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨E, hE, by simp, ?_⟩
    intro x hx y hy
    have he : x = y := funext fun j => hy j (Finset.notMem_empty j)
    simpa only [Finset.card_empty, pow_zero, one_mul, ← he] using hb x hx
  | @insert i s hi ih =>
    obtain ⟨G, hG, hm, hbound⟩ := ih
    obtain ⟨H, hH, hm', hlines⟩ := good_lines i hq hG
    refine ⟨H, hH, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [hm, hm']
    intro x hx y hxy
    let A := {t | axis i t + x ∈ G}
    have hA : MeasurableSet A := hG.preimage ((axis_measurable i).add measurable_const)
    let z := Function.update y i (x i)
    let g (t : UnitAddCircle) := f (axis i t + z)
    have hsec : (fun t => (g t : ℂ)) ∈ circleSpace N := axis_mem i z hf
    let C := ((4 / q) ^ (2 * N)) ^ s.card * c
    have hg : ∀ᵐ t ∂haarAddCircle, t ∈ A → |g t| ≤ C := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      apply hbound (axis i t + x) ht (axis i t + z)
      intro j hj
      rw [Pi.add_apply, Pi.add_apply]
      by_cases hji : j = i
      · simp only [hji, z, Function.update_self]
      · have hj' : j ∉ insert i s := by simp [hji, hj]
        simp only [z, Function.update_of_ne hji, hxy j hj']
    have hv := hR g hsec q hq hq' A hA (hlines x hx) C (by unfold C; positivity) hg
      (y i - x i)
    have he : axis i (y i - x i) + z = y := by
      funext j
      by_cases hji : j = i
      · simp [axis, z, hji]
      · simp [axis, z, hji]
    unfold g C at hv
    rw [he] at hv
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact hv

end Axis

/-- Conditional product inequality on an observed set. With d coordinates
the threshold q = α/(d+1) leaves at least q mass after the last step. -/
theorem CircleRemez.observed (hR : CircleRemez N) {α : ℝ} (hα : 0 < α)
    {f : (ι → UnitAddCircle) → ℝ} (hf : (fun x => (f x : ℂ)) ∈ crossSpace ι N)
    {E : Set (ι → UnitAddCircle)} (hE : MeasurableSet E) (hm : α ≤ (torusMeasure ι).real E)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ x ∂torusMeasure ι, x ∈ E → |f x| ≤ c)
    (y : ι → UnitAddCircle) :
    |f y| ≤ (4 * ((Fintype.card ι : ℝ) + 1) / α) ^ (2 * N * Fintype.card ι) * c := by
  classical
  let μ := torusMeasure ι
  let D := toMeasurable μ {x | ¬ (x ∈ E → |f x| ≤ c)}
  have hD : MeasurableSet D := measurableSet_toMeasurable _ _
  have hn : μ.real D = 0 := by
    unfold D
    rw [measureReal_def, measure_toMeasurable, ae_iff.mp hb, ENNReal.toReal_zero]
  have hpoint (x) (hx : x ∈ E \ D) : |f x| ≤ c := by
    by_contra h
    exact hx.2 (subset_toMeasurable μ _ (show ¬ (x ∈ E → |f x| ≤ c) from fun he => h (he hx.1)))
  let d := Fintype.card ι
  let q := α / ((d : ℝ) + 1)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 :=
    (div_le_self hα.le (by simp : (1 : ℝ) ≤ d + 1)).trans (hm.trans measureReal_le_one)
  obtain ⟨G, _, hmass, hbound⟩ :=
    relax_axes hR hf hq hq' (hE.diff hD) hc hpoint Finset.univ
  rw [measureReal_sdiff_null hn, Finset.card_univ] at hmass
  have hpos : 0 < μ.real G := by
    have he : ((d : ℝ) + 1) * q = α := mul_div_cancel₀ _ (by positivity)
    change μ.real E - (d : ℝ) * q ≤ μ.real G at hmass
    change α ≤ μ.real E at hm
    linarith only [hmass, he, hq, hm]
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero
    (μ := μ) (s := G) (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  have hy := hbound x hx y (by simp)
  unfold q d at hy
  rwa [Finset.card_univ, div_div_eq_mul_div, ← pow_mul] at hy

/-- The factor inside the power grows only linearly with dimension. -/
theorem CircleRemez.controls_linear (hR : CircleRemez N) (ι : Type) [Fintype ι]
    {α : ℝ} (hα : 0 < α) :
    Controls ι N (1 - α)
      ((4 * ((Fintype.card ι : ℝ) + 1) / α) ^ (2 * N * Fintype.card ι)) := by
  intro f hf E hE hm c hc hb y
  have hobs : α ≤ (torusMeasure ι).real Eᶜ := by
    rw [measureReal_compl hE, probReal_univ]
    linarith
  exact hR.observed hα hf hE.compl hobs hc hb y

/-- The dyadic form follows since d+1 ≤ 2^d. -/
theorem CircleRemez.controls (hR : CircleRemez N) (ι : Type) [Fintype ι]
    {α : ℝ} (hα : 0 < α) :
    Controls ι N (1 - α)
      (((2 : ℝ) ^ (Fintype.card ι + 2) / α) ^ (2 * N * Fintype.card ι)) := by
  intro f hf E hE hm c hc hb y
  have hd : (Fintype.card ι : ℝ) + 1 ≤ (2 : ℝ) ^ Fintype.card ι := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := Fintype.card ι)))
  have hbasis : 4 * ((Fintype.card ι : ℝ) + 1) ≤ (2 : ℝ) ^ (Fintype.card ι + 2) := by
    rw [pow_add]
    linarith
  refine (hR.controls_linear ι hα f hf E hE hm c hc hb y).trans ?_
  gcongr

end HyperbolicCross
