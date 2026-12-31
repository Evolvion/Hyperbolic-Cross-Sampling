import HyperbolicCross.FourthCount
import HyperbolicCross.FourthProduct
import HyperbolicCross.FourthSum

/-!
# The fourth moment without logarithmic loss

Group by the integer part of each log bandwidth. A product coefficient receives
at most the size of the smaller box in each coordinate. The induced geometric
matrix is summable in both directions.
-/

open UnitAddTorus MeasureTheory Finset

noncomputable section
namespace HyperbolicCross.Energy

variable {d N : ℕ} {f : (Fin d → UnitAddCircle) → ℂ}

def layers (d N : ℕ) := (spectrum (Fin d) N).image levels

theorem series_continuous (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    Continuous (series s c) :=
  continuous_finsetSum _ (fun k _ => continuous_const.mul (mFourier k).continuous)

theorem layer_sum (hf : f ∈ crossSpace (Fin d) N) (x : Fin d → UnitAddCircle) :
    (∑ a ∈ layers d N, series (band N a) (coeff f) x) = f x := by
  let v (k) := coeff f k * mFourier k x
  have he : (∑ k ∈ spectrum (Fin d) N, v k) = f x := by
    simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (reconstruction hf).symm x
  refine Eq.trans ?_ he
  exact sum_fiberwise_of_maps_to (g := levels) (fun _ hk => mem_image_of_mem _ hk) v

theorem layer_energy (hf : f ∈ crossSpace (Fin d) N) :
    (∑ a ∈ layers d N, (Real.sqrt (powerSum (band N a) f))^2) = mass f := by
  refine Eq.trans ?_ (parseval hf)
  apply Eq.trans (b := ∑ a ∈ layers d N, powerSum (band N a) f)
  · refine sum_congr rfl fun _ _ => Real.sq_sqrt ?_
    exact sum_nonneg fun _ _ => sq_nonneg _
  · exact sum_fiberwise_of_maps_to (g := levels) (fun _ hk => mem_image_of_mem _ hk)
      (fun k => ‖coeff f k‖^2)

theorem fourth_square (f : (Fin d → UnitAddCircle) → ℂ) :
    (∫ x, ‖f x‖^4 ∂torusMeasure (Fin d)) =
      (Real.sqrt (mass (fun x => f x * f x)))^2 := by
  unfold mass
  rw [Real.sq_sqrt (by exact integral_nonneg (fun _ => sq_nonneg _))]
  simp only [← sq, norm_pow, ← pow_mul]
  rfl

theorem pair_mass (N : ℕ) (a b : Fin d → ℕ) (f : (Fin d → UnitAddCircle) → ℂ) :
    Real.sqrt (mass (fun x => series (band N a) (coeff f) x * series (band N b) (coeff f) x)) ≤
      Real.sqrt ((4:ℝ)^d * N) * (ratio ^ Packing.gap a b *
        (Real.sqrt (powerSum (band N a) f) * Real.sqrt (powerSum (band N b) f))) := by
  have hn (s : Finset (Fin d → ℤ)) : 0 ≤ powerSum s f :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hr := ratio_pos
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  refine (product_mass (band N a) (band N b) (coeff f) (pair_count N a b)).trans_eq ?_
  rw [mul_pow, mul_pow (ratio ^ _), mul_pow (Real.sqrt (powerSum _ _)),
    Real.sq_sqrt (hn _), Real.sq_sqrt (hn _), Real.sq_sqrt (by positivity)]
  unfold powerSum
  ring

theorem product_decomposition (hf : f ∈ crossSpace (Fin d) N) (x : Fin d → UnitAddCircle) :
    f x * f x = ∑ a ∈ layers d N, ∑ b ∈ layers d N,
      series (band N a) (coeff f) x * series (band N b) (coeff f) x := by
  simp_rw [← mul_sum, ← sum_mul, layer_sum hf x]

/-- Summing the pair interactions costs only a dimension-dependent constant. -/
theorem sum_pairs (hf : f ∈ crossSpace (Fin d) N) :
    Real.sqrt (mass (fun x => f x * f x)) ≤
      Real.sqrt ((4:ℝ)^d * N) * (Packing.envelope d ratio * mass f) := by
  let S := layers d N
  let g (a b : Fin d → ℕ) (x : Fin d → UnitAddCircle) :=
    series (band N a) (coeff f) x * series (band N b) (coeff f) x
  have c (a b) : Continuous (g a b) := (series_continuous _ _).mul (series_continuous _ _)
  let v (a : Fin d → ℕ) := Real.sqrt (powerSum (band N a) f)
  have he : (∑ a ∈ S, (v a)^2) = mass f := layer_energy hf
  have hs := row_schur S v
  rw [he] at hs
  have hd : (fun x => f x * f x) = fun x => ∑ a ∈ S, ∑ b ∈ S, g a b x :=
    funext (product_decomposition hf)
  rw [hd]
  refine (mass_sum S (fun a x => ∑ b ∈ S, g a b x)
    (fun a _ => continuous_finsetSum S (fun b _ => c a b))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  exact (mass_sum S (g a) (fun b _ => c a b)).trans
    (sum_le_sum fun b _ => pair_mass N a b f)

/-- The L² to L⁴ inequality with no power of the logarithm in the loss. -/
theorem fourth_bound (d : ℕ) :
    Fourth (Fin d) ((2:ℝ)^d * Packing.envelope d ratio) := by
  intro N _ f hf
  rw [fourth_square]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (sum_pairs hf) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow (Packing.envelope d ratio),
    mul_pow ((2:ℝ)^d), pow_right_comm (2:ℝ), show (2:ℝ)^2 = 4 by norm_num]
  ring

end HyperbolicCross.Energy
