import HyperbolicCross.KernelAction

/-!
# The polynomial form of the reproducing kernel lemma

The symbol in the finite expansion agrees with the Fourier coefficient
defined by integration, including outside the enclosing cross.
-/

open MeasureTheory UnitAddTorus Finset

noncomputable section
namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s n N : ℕ}

theorem poly_fourier (w : Bool) (s n : ℕ) :
    let S := simplex ι n
    poly w s S ∈ crossSpace ι (extent (Fintype.card ι) s n) ∧
    ∀ k, Energy.coeff (poly w s S) k = (coeffs w s S k : ℂ) := by
  intro S
  let T := Energy.spectrum ι (extent (Fintype.card ι) s n)
  have he : poly w s S = ∑ k ∈ T, (coeffs w s S k : ℂ) • (fun x => mFourier k x) := by
    funext x
    rw [Finset.sum_apply]
    exact (poly_expansion w (s := s) (S := S) (n := n) (subset_refl _) x).symm
  rw [he]
  constructor
  · refine Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨k, Energy.mem_spectrum.mp hk, rfl⟩
  intro k
  rw [Energy.coeff_sum T (fun j => (coeffs w s S j : ℂ) • (fun x => mFourier j x))
    (fun j _ => continuous_const.mul (mFourier j).continuous) k]
  simp_rw [Energy.coeff_smul, Energy.coeff_mode]
  by_cases hk : k ∈ T
  · simp [hk]
  · have hz : coeffs w s S k = 0 := by
      refine sum_eq_zero fun j hj => ?_
      by_contra h
      exact hk (Energy.mem_spectrum.mpr (signature_support w (mem_simplex.mp hj) h))
    simp [hk, hz]

/-- Lemma 7. A single trigonometric polynomial satisfies the three requirements. -/
theorem simultaneous [Nonempty ι] (hN : 1 ≤ N) (hs : 1 ≤ s) :
    let d := Fintype.card ι
    ∃ K ∈ crossSpace ι (extent d s (depth d N s)),
      (∀ k, Energy.cost k ≤ N → Energy.coeff K k = 1) ∧
      (∫ x, ‖K x‖ ∂torusMeasure ι) ≤ normConstant d *
        (1 + (Nat.log 2 N : ℝ) / s) ^ (d - 1) ∧
      (∀ x, ‖K x‖ ≤ normConstant d * N * 2^(d*s)) ∧
      ∀ f ∈ crossSpace ι N, ∀ x, (∫ y, K (x-y) * f y ∂torusMeasure ι) = f x := by
  intro d
  obtain ⟨hm, he⟩ := poly_fourier (ι := ι) true s (depth d N s)
  refine ⟨_, hm, ?_, integral_depth true N s, bound_depth hN hs,
    fun _ hf x => congrFun (reproduce true hs hf) x⟩
  intro k hk
  rw [he, coeffs_low true hs hk, Complex.ofReal_one]

end HyperbolicCross.Kernel
