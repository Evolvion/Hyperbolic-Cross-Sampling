import HyperbolicCross.EnergyDefs

/-!
# Finite Fourier analysis of the energy blocks

Orthogonality is with respect to the product Haar probability. All inversion
and Parseval identities below use finite sums. The block index of a frequency
records the remaining bandwidth available to a new coordinate.
-/

open MeasureTheory AddCircle UnitAddTorus ComplexConjugate

noncomputable section

namespace HyperbolicCross.Energy

variable {ι : Type} [Fintype ι] {N j : ℕ}

theorem integrable_coeff {f : (ι → UnitAddCircle) → ℂ}
    (hf : Integrable f (torusMeasure ι)) (k : ι → ℤ) :
    Integrable (fun x => f x * conj (mFourier k x)) (torusMeasure ι) := by
  refine hf.mul_bdd (c := 1)
    (Complex.continuous_conj.comp (mFourier k).continuous).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Complex.norm_conj]
  exact (mFourier k).norm_coe_le_norm x |>.trans_eq mFourier_norm

/-- The characters are orthonormal under the same Haar normalization. -/
theorem coeff_mode (l k : ι → ℤ) [DecidableEq ι] :
    coeff (fun x => mFourier l x) k = if l = k then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) k l
  simpa only [ContinuousMap.inner_toLp, eq_comm, coeff] using! h

theorem coeff_smul (c : ℂ) (f : (ι → UnitAddCircle) → ℂ) (k : ι → ℤ) :
    coeff (c • f) k = c * coeff f k := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem coeff_add {f g : (ι → UnitAddCircle) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (k : ι → ℤ) : coeff (f + g) k = coeff f k + coeff g k := by
  simp only [coeff, Pi.add_apply, add_mul]
  exact integral_add
    (integrable_coeff (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) k)
    (integrable_coeff (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) k)

theorem coeff_sum {α : Type} (s : Finset α) (g : α → (ι → UnitAddCircle) → ℂ)
    (hg : ∀ a ∈ s, Continuous (g a)) (k : ι → ℤ) :
    coeff (∑ a ∈ s, g a) k = ∑ a ∈ s, coeff (g a) k := by
  simp only [coeff, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum s (fun a ha =>
    integrable_coeff ((hg a ha).integrable_of_hasCompactSupport (.of_compactSpace _)) k)

/-- Pairing with a finite Fourier sum only sees its listed frequencies. -/
theorem integrate_series {s : Finset (ι → ℤ)} {f g : (ι → UnitAddCircle) → ℂ}
    (hi : Integrable f (torusMeasure ι)) (hc : ∀ k ∈ s, coeff f k = coeff g k) :
    (∫ x, f x * conj ((∑ k ∈ s, coeff g k • (fun x => mFourier k x)) x)
      ∂torusMeasure ι) = (powerSum s g : ℂ) := by
  have he (x : ι → UnitAddCircle) :
      f x * conj ((∑ k ∈ s, coeff g k • (fun x => mFourier k x)) x) =
      ∑ k ∈ s, conj (coeff g k) * (f x * conj (mFourier k x)) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum s (fun k _ => (integrable_coeff hi k).const_mul _),
    powerSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, Complex.sq_norm, ← Complex.mul_conj, mul_comm]
  exact congrArg (fun z => z * conj (coeff g k)) (hc k hk)

theorem cost_pos (k : ι → ℤ) : 0 < cost k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- The bounding box in the finite spectrum imposes no extra restriction. -/
theorem mem_spectrum {k : ι → ℤ} {N : ℕ} : k ∈ spectrum ι N ↔ cost k ≤ N := by
  classical
  rw [spectrum, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun hk => ⟨?_, hk⟩⟩
  intro i
  have hh : max 1 (k i).natAbs ≤ cost k :=
    Finset.single_le_prod (fun j _ => le_max_left 1 (k j).natAbs) (Finset.mem_univ i)
  rw [Finset.mem_Icc]
  omega

theorem block_budget {k : ι → ℤ} {N j : ℕ} (hk : k ∈ block ι N j) :
    cost k ≤ N / 2 ^ j := by
  obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp hk
  have hpos : 1 ≤ N / cost k := (Nat.le_div_iff_mul_le (cost_pos k)).mpr
    (by simpa only [one_mul] using mem_spectrum.mp hs)
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← Nat.le_div_iff_mul_le (cost_pos k)]
  exact Nat.pow_log_le_self _ (Nat.ne_of_gt hpos)

/-- Partition the frequencies by the integer part of their remaining log bandwidth. -/
theorem block_sum (N : ℕ) (f : (ι → UnitAddCircle) → ℂ) :
    (∑ j ∈ Finset.range (Nat.log 2 N + 1), powerSum (block ι N j) f) =
      powerSum (spectrum ι N) f := by
  apply Finset.sum_fiberwise_of_maps_to (g := group N)
  intro k _
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self N _)))

theorem cross_continuous {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N) :
    Continuous f := by
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨k, _, rfl⟩
    exact (mFourier k).continuous
  | zero => exact continuous_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact continuous_const.smul h

/-- Finite Fourier inversion on the actual product cross. -/
theorem reconstruction {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N) :
    f = ∑ k ∈ spectrum ι N, coeff f k • (fun x => mFourier k x) := by
  classical
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨l, hl, rfl⟩
    have hs : l ∈ spectrum ι N := mem_spectrum.mpr hl
    simp only [coeff_mode, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, hs, ite_true]
  | zero =>
    simp only [coeff, Pi.zero_apply, zero_mul, integral_zero, zero_smul, Finset.sum_const_zero]
  | add f g hf hg h₁ h₂ =>
    have cf := cross_continuous (N := N) (f := f) hf
    have cg := cross_continuous (N := N) (f := g) hg
    simp only [coeff_add cf cg, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) h₁ h₂
  | smul a f _ h =>
    simp only [coeff_smul, mul_smul, ← Finset.smul_sum]
    exact congrArg (a • ·) h

/-- Parseval for a member of the finite-dimensional polynomial space. -/
theorem parseval {N : ℕ} {f : (ι → UnitAddCircle) → ℂ} (hf : f ∈ crossSpace ι N) :
    powerSum (spectrum ι N) f = mass f := by
  have hi : Integrable f (torusMeasure ι) :=
    (cross_continuous hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integrate_series (s := spectrum ι N) (g := f) hi (fun _ _ => rfl)
  rw [← reconstruction hf] at he
  apply Complex.ofReal_injective
  rw [← he, mass, ← integral_complex_ofReal]
  simp only [Complex.sq_norm, Complex.mul_conj]

/-- Fixing the distinguished coordinate preserves the frequency budget. -/
theorem slice_cross {N : ℕ} {f : (Option ι → UnitAddCircle) → ℂ}
    (hf : f ∈ crossSpace (Option ι) N) (y : UnitAddCircle) :
    (fun x => f (assemble y x)) ∈ crossSpace ι N := by
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨l, hl, rfl⟩
    rw [Fintype.prod_option] at hl
    have he : (fun x => mFourier l (assemble y x)) =
        fourier (l none) y • (fun x => mFourier (fun i => l (some i)) x) := by
      funext x
      exact mFourier_assemble l y x
    rw [he]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨fun i => l (some i),
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))).trans hl,
      rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => exact Submodule.smul_mem _ a h

/-- After taking a coefficient on the remaining axes, only the matching
tail frequency survives. The dyadic block then bounds the first frequency. -/
private theorem circle_mode {l : Option ι → ℤ} (hl : cost l ≤ N)
    {k : ι → ℤ} (hk : k ∈ block ι N j) :
    (fun y => coeff (fun x => mFourier l (assemble y x)) k) ∈ circleSpace (2 ^ (j + 1)) := by
  classical
  let v (i : ι) := l (some i)
  have he (y : UnitAddCircle) :
      coeff (fun x => mFourier l (assemble y x)) k =
        fourier (l none) y * (if v = k then 1 else 0) := by
    have hmode : (fun x => mFourier l (assemble y x)) =
        fourier (l none) y • (fun x => mFourier v x) := by
      funext x
      exact mFourier_assemble l y x
    rw [hmode, coeff_smul, coeff_mode]
  simp_rw [he]
  by_cases hv : v = k
  · simp only [hv, ite_true, mul_one]
    apply Submodule.subset_span
    refine ⟨l none, ?_, rfl⟩
    unfold cost at hl
    rw [Fintype.prod_option] at hl
    have htail : max 1 (l none).natAbs * cost k ≤ N := by rw [← hv]; exact hl
    have hfirst := (Nat.le_div_iff_mul_le (cost_pos k)).mpr htail
    have hj : Nat.log 2 (N / cost k) = j := (Finset.mem_filter.mp hk).2
    rw [← hj]
    exact (le_max_right _ _).trans (hfirst.trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N / cost k)).le)
  · simp only [ite_eq_right hv, mul_zero]
    exact Submodule.zero_mem _

/-- A partial Fourier coefficient in block j is a univariate polynomial of
degree at most 2^(j+1). -/
theorem slice_circle {N j : ℕ} {f : (Option ι → UnitAddCircle) → ℂ}
    (hf : f ∈ crossSpace (Option ι) N) {k : ι → ℤ} (hk : k ∈ block ι N j) :
    (fun y => coeff (fun x => f (assemble y x)) k) ∈ circleSpace (2 ^ (j + 1)) := by
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨l, hl, rfl⟩
    exact circle_mode (l := l) hl hk
  | zero =>
    simp only [coeff, Pi.zero_apply, zero_mul, integral_zero]
    exact Submodule.zero_mem _
  | add f g hf hg h₁ h₂ =>
    have he (y : UnitAddCircle) :
        coeff (fun x => (f + g) (assemble y x)) k =
          coeff (fun x => f (assemble y x)) k + coeff (fun x => g (assemble y x)) k :=
      coeff_add (cross_continuous (slice_cross (N := N) (f := f) hf y))
        (cross_continuous (slice_cross (N := N) (f := g) hg y)) k
    simp_rw [he]
    exact Submodule.add_mem _ h₁ h₂
  | smul a f _ h =>
    have he (y : UnitAddCircle) :
        coeff (fun x => (a • f) (assemble y x)) k =
          a * coeff (fun x => f (assemble y x)) k :=
      coeff_smul a (fun x => f (assemble y x)) k
    simp_rw [he]
    exact Submodule.smul_mem _ a h

end HyperbolicCross.Energy
