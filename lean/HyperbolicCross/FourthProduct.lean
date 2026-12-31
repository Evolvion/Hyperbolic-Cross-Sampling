import HyperbolicCross.FourthDefs

/-!
# Energy of a product of two finite Fourier sums

Group the terms by their output frequency. Orthogonality separates these
groups, and Cauchy–Schwarz costs at most the number of input pairs in each
group.
-/

open UnitAddTorus MeasureTheory ComplexConjugate

noncomputable section

namespace HyperbolicCross.Energy

variable {d : ℕ}

/-- Parseval for an arbitrary finite frequency set and prescribed coefficients. -/
private theorem finite_series_mass (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    mass (series s c) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  let g (k : Fin d → ℤ) := c k • (fun x => mFourier k x)
  have hg (k) : Continuous (g k) := continuous_const.mul (mFourier k).continuous
  have he : series s c = ∑ k ∈ s, g k := by
    funext x
    simp only [series, g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hc (k) (hk : k ∈ s) : coeff (series s c) k = c k := by
    rw [he, coeff_sum _ _ (fun l _ => hg l)]
    simp only [g, coeff_smul, coeff_mode, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hk, ite_true]
  have hi : Integrable (series s c) (torusMeasure (Fin d)) := by
    rw [he]
    exact integrable_finsetSum' _ fun k _ =>
      (hg k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : (∑ k ∈ s, coeff (series s c) k • (fun x => mFourier k x)) = series s c :=
    (Finset.sum_congr rfl fun k hk => congrArg (· • (fun x => mFourier k x)) (hc k hk)).trans he.symm
  have hp := integrate_series (s := s) (g := series s c) hi (fun _ _ => rfl)
  rw [hs] at hp
  calc
    _ = powerSum s (series s c) := by
      apply Complex.ofReal_injective
      rw [mass, ← integral_complex_ofReal, ← hp]
      simp only [Complex.sq_norm, Complex.mul_conj]
    _ = _ := Finset.sum_congr rfl fun k hk => by rw [hc k hk]

private theorem fiber_bound {α : Type} (s : Finset α) (w : α → ℂ) {U : ℝ}
    (hU : (s.card : ℝ) ≤ U) : ‖∑ p ∈ s, w p‖ ^ 2 ≤ U * ∑ p ∈ s, ‖w p‖ ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun p => ‖w p‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hc.trans (mul_le_mul_of_nonneg_right hU (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- The maximum number of pairs with any given sum controls product energy. -/
theorem product_mass (s t : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    {U : ℝ} (hU : ∀ u, ((multiplied s t u).card : ℝ) ≤ U) :
    mass (fun x => series s c x * series t c x) ≤
      U * (∑ k ∈ s, ‖c k‖ ^ 2) * (∑ k ∈ t, ‖c k‖ ^ 2) := by
  let output (p : (Fin d → ℤ) × (Fin d → ℤ)) := p.1 + p.2
  let w (p : (Fin d → ℤ) × (Fin d → ℤ)) := c p.1 * c p.2
  let R := (s ×ˢ t).image output
  let a (u : Fin d → ℤ) := ∑ p ∈ multiplied s t u, w p
  have hR (p) (hp : p ∈ s ×ˢ t) : output p ∈ R := Finset.mem_image_of_mem _ hp
  have he : (fun x => series s c x * series t c x) = series R a := by
    funext x
    calc
      _ = ∑ p ∈ s ×ˢ t, w p * mFourier (output p) x := by
        rw [series, series, Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [output, w, mFourier_add]
        ring
      _ = ∑ u ∈ R, ∑ p ∈ multiplied s t u, w p * mFourier (output p) x :=
        (Finset.sum_fiberwise_of_maps_to hR _).symm
      _ = series R a x := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [show output p = u from (Finset.mem_filter.mp hp).2]
  rw [he, finite_series_mass]
  calc
    _ ≤ ∑ u ∈ R, U * ∑ p ∈ multiplied s t u, ‖w p‖ ^ 2 :=
      Finset.sum_le_sum fun u _ => fiber_bound _ w (hU u)
    _ = U * ∑ p ∈ s ×ˢ t, ‖w p‖ ^ 2 := by
      rw [← Finset.mul_sum]
      exact congrArg (U * ·) (Finset.sum_fiberwise_of_maps_to hR (fun p => ‖w p‖ ^ 2))
    _ = _ := by
      rw [mul_assoc U, Finset.sum_mul_sum, Finset.sum_product]
      simp only [w, norm_mul, mul_pow]

end HyperbolicCross.Energy
