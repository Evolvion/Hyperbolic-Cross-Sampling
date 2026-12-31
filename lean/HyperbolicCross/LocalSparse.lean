import HyperbolicCross.LocalSparseOverlap

/-!
# Local control of the kernel on a sparse set

In each coordinate the majorant uses one level below the summand whenever
possible. The original shape still controls the decay of its local mean,
so one geometric row estimate suffices for the entire operator.
-/

open MeasureTheory UnitAddTorus Finset
noncomputable section
namespace HyperbolicCross.Kernel

variable {d n p : ℕ} {l A M b : ℝ} {S : Set (Fin d → UnitAddCircle)}
  {f : (Fin d → UnitAddCircle) → ℂ} {a j : Fin d → ℕ}

/-- The shape of the majorant from the difference of adjacent levels. -/
def sparseBase (j : Fin d → ℕ) : Fin d → ℕ := fun i ↦ j i - 1

theorem sparseBase_le (j : Fin d → ℕ) : sparseBase j ≤ j :=
  fun i ↦ Nat.sub_le (j i) 1

theorem sparseBase_mem (hj : j ∈ simplex (Fin d) n) :
    sparseBase j ∈ simplex (Fin d) n :=
  mem_simplex.mpr ((sum_le_sum (fun i _ ↦ sparseBase_le j i)).trans (mem_simplex.mp hj))

private theorem layer_coarser (w : Bool) (k : ℕ) (u : UnitAddCircle) :
    ‖layer w 4 k u‖ ≤ (88 * 16) * 2^(4*(k-1)) * peak (4*(k-1)) u ^ 4 := by
  refine (layer_bound w 4 k u).trans ?_
  rw [mul_assoc (88:ℝ) 16]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
  rw [show (16:ℝ) = 2^4 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem tensor_sparse_bound (w : Bool) (j : Fin d → ℕ) (x y : Fin d → UnitAddCircle) :
    ‖tensor w 4 j (x-y)‖ ≤ (88 * 16:ℝ)^d * scale (sparseBase j) *
      bump (sparseBase j) x y ^ 4 := by
  rw [tensor, norm_prod]
  refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ layer_coarser w (j i) ((x-y) i))).trans_eq ?_
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum,
    prod_pow, ← mul_sum, scale, bump, atom, sparseBase]
  rw [mul_pow (88:ℝ)]


private theorem tensor_set_integrable (w : Bool) (hf : Continuous f)
    (j : Fin d → ℕ) (x : Fin d → UnitAddCircle) :
    Integrable (fun y ↦ tensor w 4 j (x-y) * f y) ((torusMeasure (Fin d)).restrict S) :=
  (((tensor_continuous w 4 j).comp (continuous_const.sub continuous_id)).mul hf
    ).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem tensor_set_bound (w : Bool) (hf : Continuous f)
    (hfm : ∀ x, ‖f x‖ ≤ M) (j : Fin d → ℕ) (x : Fin d → UnitAddCircle) :
    ‖∫ y in S, tensor w 4 j (x-y) * f y ∂torusMeasure (Fin d)‖ ≤
      ((88 * 16:ℝ)^d * M) * sparseWeight S (sparseBase j) x := by
  refine (norm_integral_le_integral_norm _).trans ?_
  unfold sparseWeight
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_mono (tensor_set_integrable w hf j x).norm
    ((((bump_continuous _ x).pow 4).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) ?_
  intro y
  simp only [norm_mul]
  exact (mul_le_mul (tensor_sparse_bound w j x y) (hfm y) (norm_nonneg _)
    ((norm_nonneg _).trans (tensor_sparse_bound w j x y))).trans_eq (by ring)

/-- Pointwise domination of the integral operator by sparse weights. -/
theorem sparse_operator_dom (w : Bool) (hf : Continuous f)
    (hfm : ∀ x, ‖f x‖ ≤ M) (S : Set (Fin d → UnitAddCircle))
    (n : ℕ) (x : Fin d → UnitAddCircle) :
    ‖∫ y in S, poly w 4 (simplex (Fin d) n) (x-y) * f y ∂torusMeasure (Fin d)‖ ≤
      ((88 * 16:ℝ)^d * M) * ∑ j ∈ simplex (Fin d) n, sparseWeight S (sparseBase j) x := by
  simp_rw [poly, sum_mul]
  rw [integral_finsetSum _ (fun j _ ↦ tensor_set_integrable w hf j x), mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ ↦ tensor_set_bound w hf hfm j x))


/-- Explicit constant for the sparse integral operator at exponent p. -/
def sparseConstant (d p : ℕ) : ℝ :=
  (88 * 16:ℝ)^d * Packing.envelope d ((1/2:ℝ)^(1/(2*(p:ℝ))))

theorem sparseConstant_pos (d : ℕ) {p : ℕ} (hp : 1 ≤ p) : 0 < sparseConstant d p := by
  have hp0 : 0 < p := hp
  exact mul_pos (by positivity) (Packing.envelope_pos _ (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)))

/-- The soft density condition and total missing mass yield a local Lᵖ
bound, uniformly in the level, the centre and the choice of kernel. -/
theorem local_sparse (w : Bool) (hp : 1 ≤ p) (hl : 0 < l) (hA : 0 < A)
    (hM : 0 ≤ M) (hf : Continuous f) (hfm : ∀ x, ‖f x‖ ≤ M)
    (hS : MeasurableSet S) (hSb : (torusMeasure (Fin d)).real S ≤ b)
    (hb : (2:ℝ)^(4*n)*b ≤ A)
    (hd : ∀ j ∈ simplex (Fin d) n, ∀ z, scale j *
      (∫ y in S, bump j z y ^ 4 ∂torusMeasure (Fin d)) ≤ l)
    (ha : a ∈ simplex (Fin d) n) (z : Fin d → UnitAddCircle) :
    localNorm p a z
      (fun x ↦ ∫ y in S, poly w 4 (simplex (Fin d) n) (x-y) * f y ∂torusMeasure (Fin d)) ≤
      sparseConstant d p * l^(1-1/(2*(p:ℝ))) * A^(1/(2*(p:ℝ))) * M := by
  have hc : Continuous (Function.uncurry (fun x y ↦
      poly w 4 (simplex (Fin d) n) (x-y) * f y)) :=
    ((poly_continuous _ _ _).comp (continuous_fst.sub continuous_snd)).mul
      (hf.comp continuous_snd)
  have hu : (localMeasure a z).real Set.univ = 1 := by simp [Measure.real]
  have he := Sparse.sparse_moment (a := a) (s := simplex (Fin d) n)
    (w := fun j ↦ sparseWeight S (sparseBase j))
    (M := (88 * 16:ℝ)^d * M)
    MeasurableSet.univ (by rw [hu]; norm_num : 0 < (localMeasure a z).real Set.univ)
    (by exact_mod_cast hp : (1:ℝ) ≤ p) hl hA (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by positivity)
    (fun _ _ ↦ sparseWeight_measurable _ _)
    (fun _ _ x _ ↦ sparseWeight_nonneg _ _ x)
    (fun _ hj x _ ↦ hd _ (sparseBase_mem hj) x)
    (fun j hj ↦ sparseWeight_average hS hSb hb ha hj (sparseBase_le j) z)
    (hc.stronglyMeasurable.integral_prod_right (ν := (torusMeasure (Fin d)).restrict S)
      ).aestronglyMeasurable
    (fun x _ ↦ sparse_operator_dom w hf hfm S n x)
  simp only [Sparse.moment, Sparse.average, Real.rpow_natCast, Measure.restrict_univ, hu,
    div_one, show (1:ℝ) / 2 / p = 1 / (2*(p:ℝ)) by ring] at he
  unfold localNorm sparseConstant
  exact he.trans_eq (by ring)

end HyperbolicCross.Kernel
