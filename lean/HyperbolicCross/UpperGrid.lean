import HyperbolicCross.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# An exact, stable rule on the circle

The kernel is a product of two one-sided Fourier sums. On the grid, discrete
orthogonality proves reproduction and computes both quadratic means.
-/

open AddCircle ComplexConjugate

noncomputable section

namespace HyperbolicCross

/-- The j-th point of the uniform grid of length L. -/
def gridPoint (L : ℕ) (j : Fin L) : UnitAddCircle := ↑((j.val : ℝ) / L)

/-- Four equally spaced samples per unit of bandwidth. -/
def nodes (M : ℕ) : Finset UnitAddCircle := by
  classical
  exact Finset.univ.image (gridPoint (4 * M))

theorem nodes_card (M : ℕ) : (nodes M).card ≤ 4 * M := by
  classical
  unfold nodes
  exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- Orthogonality in the range where no nonzero frequency can alias to zero. -/
theorem grid_sum {L : ℕ} (hL : 0 < L) {k : ℤ} (hk : k.natAbs < L) :
    (∑ r : Fin L, fourier k (gridPoint L r)) = if k = 0 then (L : ℂ) else 0 := by
  let : NeZero L := ⟨hL.ne'⟩
  have he (r : Fin L) : gridPoint L r = ZMod.toAddCircle (ZMod.finEquiv L r) := by
    rw [ZMod.toAddCircle_apply]
    cases L with
    | zero => omega
    | succ n => rfl
  have hzero : (k : ZMod L) = 0 ↔ k = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hk),
      fun h => h ▸ dvd_zero _⟩
  calc
    _ = ∑ r : ZMod L, ZMod.stdAddChar (r * (k : ZMod L)) := by
      refine Fintype.sum_equiv (ZMod.finEquiv L).toEquiv _ _ fun r => ?_
      rw [fourier_apply, he, ← map_zsmul, zsmul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), ZMod.card]
      simp only [hzero]
      split <;> simp

private theorem grid_pair {L : ℕ} (hL : 0 < L) (x : UnitAddCircle)
    {k n : ℤ} (hk : (k - n).natAbs < L) :
    (∑ r : Fin L, fourier n (x - gridPoint L r) * fourier k (gridPoint L r)) =
      if k = n then (L : ℂ) * fourier k x else 0 := by
  have hf (y : UnitAddCircle) :
      fourier n (x - y) * fourier k y = fourier (k - n) y * fourier n x := by
    rw [sub_eq_add_neg k n, fourier_add]
    simp only [sub_eq_add_neg, fourier_apply, smul_add, smul_neg, neg_smul,
      toCircle_add, Circle.coe_mul]
    ring
  simp_rw [hf]
  rw [← Finset.sum_mul, grid_sum hL hk]
  simp only [sub_eq_zero]
  split
  · subst n
    rfl
  · exact zero_mul _

private def partialSum (a : ℕ) (t : UnitAddCircle) : ℂ :=
  ∑ i : Fin a, fourier (i.val : ℤ) t

private def kernel (u : ℤ) (a b : ℕ) (t : UnitAddCircle) : ℂ :=
  fourier u t * partialSum a t * conj (partialSum b t)

private theorem kernel_expand (u : ℤ) (a b : ℕ) (t : UnitAddCircle) :
    kernel u a b t =
      ∑ i : Fin a, ∑ j : Fin b, fourier (u + i.val - j.val) t := by
  simp only [kernel, partialSum, map_sum, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
    fourier_add, fourier_neg]
  rw [Finset.sum_comm]

/-- The normalized kernel V_M used by the sampling rule. -/
def poussinKernel (M : ℕ) (x : UnitAddCircle) : ℂ :=
  kernel M M (3*M) x / (M:ℂ)

private theorem partialSum_split (a b : ℕ) (x : UnitAddCircle) :
    partialSum (a+b) x = partialSum a x + fourier a x * partialSum b x := by
  have he (n : ℕ) : partialSum n x = ∑ i ∈ Finset.range n, fourier (i : ℤ) x := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  simp only [he, Finset.sum_range_add, Finset.mul_sum, Nat.cast_add, fourier_add]

/-- Splitting the three blocks gives the difference of two squared Dirichlet sums. -/
theorem kernel_difference (M : ℕ) (x : UnitAddCircle) :
    kernel M M (3*M) x =
      ((‖partialSum (2*M) x‖^2 - ‖partialSum M x‖^2 : ℝ) : ℂ) := by
  have h2 : partialSum (2*M) x = partialSum M x + fourier M x * partialSum M x := by
    simpa only [two_mul] using partialSum_split M M x
  have h3 : partialSum (3*M) x = partialSum M x + fourier M x * partialSum (2*M) x := by
    rw [show 3*M = M + 2*M by omega, partialSum_split]
  have hz : fourier M x * conj (fourier M x) = 1 := by
    rw [← fourier_neg, ← fourier_add, add_neg_cancel, fourier_zero]
  rw [kernel, h3, map_add, map_mul, Complex.ofReal_sub,
    Complex.sq_norm, Complex.sq_norm, ← Complex.mul_conj, ← Complex.mul_conj]
  calc
    _ = fourier M x * partialSum M x * conj (partialSum M x) +
        (fourier M x * conj (fourier M x)) * partialSum M x * conj (partialSum (2*M) x) := by ring
    _ = _ := by
      rw [hz, h2, map_add, map_mul]
      linear_combination -(partialSum M x * conj (partialSum M x)) * hz

/-- The de la Vallée Poussin identity with H_n = n times the normalized peak. -/
theorem poussinKernel_eq_fejer {M : ℕ} (hM : 0 < M) (x : UnitAddCircle) :
    poussinKernel M x =
      ((2 * (((2*M:ℕ):ℝ) * stripPeak (2*M) x) - (M:ℝ) * stripPeak M x : ℝ) : ℂ) := by
  rw [poussinKernel, kernel_difference, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  congr 1
  unfold stripPeak partialSum
  rw [Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem poussinKernel_coeff (M : ℕ) (k : ℤ) :
    fourierCoeff (poussinKernel M) k =
      (∑ i : Fin M, ∑ j : Fin (3*M), if k = (M:ℤ)+i.val-j.val then 1 else 0 : ℂ) / (M:ℂ) := by
  let v (u : Fin M × Fin (3*M)) := (M:ℤ) + u.1.val - u.2.val
  have he : poussinKernel M = fun x : UnitAddCircle => (∑ u, fourier (v u) x) / (M:ℂ) := by
    funext x
    rw [poussinKernel, kernel_expand, Fintype.sum_prod_type]
  rw [he, character_sum_coeff, Fintype.sum_prod_type]

/-- Every frequency of V_M has absolute value strictly below 2M. -/
theorem poussinKernel_support {M : ℕ} {k : ℤ} (hk : 2*M ≤ k.natAbs) :
    fourierCoeff (poussinKernel M) k = 0 := by
  rw [poussinKernel_coeff, Finset.sum_eq_zero, zero_div]
  intro i _
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- On the full closed band each i has a unique matching j. -/
theorem poussinKernel_reproduces {M : ℕ} (hM : 0 < M) {k : ℤ} (hk : k.natAbs ≤ M) :
    fourierCoeff (poussinKernel M) k = 1 := by
  have he (i : Fin M) :
      (∑ j : Fin (3*M), if k = (M:ℤ)+i.val-j.val then 1 else 0 : ℂ) = 1 := by
    let j₀ : Fin (3*M) := ⟨((M:ℤ)+i.val-k).toNat, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left (by dsimp [j₀]; omega)
    · intro j _ hj
      apply ite_eq_right
      intro h
      exact hj (Fin.ext (by dsimp [j₀]; omega))
    · simp
  rw [poussinKernel_coeff]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hM.ne')

/-- For each i, exactly one j satisfies u+i−j=k, and no other term aliases. -/
private theorem kernel_sum {L a b : ℕ} (hL : 0 < L) (hb : b ≤ L)
    (u k : ℤ) (x : UnitAddCircle)
    (hmatch : ∀ i : Fin a, 0 ≤ u + i.val - k ∧ u + i.val - k < b) :
    (∑ r : Fin L, kernel u a b (x - gridPoint L r) * fourier k (gridPoint L r)) =
      (a : ℂ) * (L * fourier k x) := by
  simp_rw [kernel_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [← nsmul_eq_mul, ← Fintype.card_fin a, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hi := hmatch i
  have hdiff (j : Fin b) : (k - (u + i.val - j.val)).natAbs < L := by omega
  let j₀ : Fin b := ⟨(u + i.val - k).toNat, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have hj : k = u + i.val - j₀.val := by dsimp [j₀]; omega
    rw [grid_pair hL x (hdiff j₀), ite_eq_left hj]
  · intro j _ hj
    have hne : k ≠ u + i.val - j.val := by
      intro he
      apply hj
      apply Fin.ext
      dsimp [j₀]
      omega
    rw [grid_pair hL x (hdiff j), ite_eq_right hne]
  · simp

/-- Exact discrete energy, including for a translated Fourier sum. -/
private theorem partialSum_energy {L a : ℕ} (hL : 0 < L) (ha : a ≤ L)
    (x : UnitAddCircle) :
    (∑ r : Fin L, ‖partialSum a (x - gridPoint L r)‖ ^ 2) = (a : ℝ) * L := by
  have he := kernel_sum (a := a) hL ha 0 0 x (by intro i; omega)
  apply Complex.ofReal_injective
  simpa only [kernel, fourier_zero, one_mul, mul_one, Complex.ofReal_sum,
    Complex.sq_norm, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_natCast] using he

/-- A linear reconstruction at x from the 4M equally spaced samples. -/
def rule (M : ℕ) (x : UnitAddCircle) : (UnitAddCircle → ℂ) →ₗ[ℂ] ℂ where
  toFun f :=
    (∑ r : Fin (4 * M), kernel M M (3 * M) (x - gridPoint (4 * M) r) *
      f (gridPoint (4 * M) r)) / ((M : ℂ) * ((4 * M : ℕ) : ℂ))
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The rule is the grid average with the normalized kernel V_M. -/
theorem rule_eq_poussinKernel (M : ℕ) (x : UnitAddCircle) (f : UnitAddCircle → ℂ) :
    rule M x f = (∑ r : Fin (4*M), f (gridPoint (4*M) r) *
      poussinKernel M (x - gridPoint (4*M) r)) / ((4*M:ℕ):ℂ) := by
  change (∑ r : Fin (4*M), kernel M M (3*M) (x - gridPoint (4*M) r) *
    f (gridPoint (4*M) r)) / ((M:ℂ) * ((4*M:ℕ):ℂ)) = _
  rw [← div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [poussinKernel, ← mul_div_assoc, mul_comm]

/-- All modes up to and including bandwidth M are reproduced exactly. -/
theorem rule_mode {M : ℕ} (hM : 0 < M) {k : ℤ} (hk : k.natAbs ≤ M)
    (x : UnitAddCircle) : rule M x (fun y => fourier k y) = fourier k x := by
  have h := kernel_sum (a := M) (L := 4 * M) (b := 3 * M) (by omega) (by omega) M k x
    (by intro i; omega)
  change (∑ r : Fin (4 * M), kernel M M (3 * M) (x - gridPoint (4 * M) r) *
    fourier k (gridPoint (4 * M) r)) / _ = _
  have hne : (M : ℂ) * ((4 * M : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show M * (4 * M) ≠ 0 by positivity)
  rw [h, ← mul_assoc, mul_div_cancel_left₀ _ hne]

private theorem kernel_mass {M : ℕ} (hM : 0 < M) (x : UnitAddCircle) :
    (∑ r : Fin (4 * M), ‖kernel M M (3 * M) (x - gridPoint (4 * M) r)‖) ≤
      Real.sqrt 3 * ((M : ℝ) * ((4 * M : ℕ) : ℝ)) := by
  have hL : 0 < 4 * M := by omega
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun r : Fin (4 * M) => ‖partialSum M (x - gridPoint (4 * M) r)‖)
    (fun r : Fin (4 * M) => ‖partialSum (3 * M) (x - gridPoint (4 * M) r)‖)
  rw [partialSum_energy hL (show M ≤ 4 * M by omega) x,
    partialSum_energy hL (show 3 * M ≤ 4 * M by omega) x] at he
  simp only [kernel, norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_conj]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  refine he.trans_eq ?_
  push_cast
  ring

/-- Discrete Cauchy–Schwarz gives the sharper stability factor √3. -/
theorem rule_bound_sqrt_three {M : ℕ} (hM : 0 < M) (x : UnitAddCircle)
    (f : UnitAddCircle → ℂ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ y ∈ nodes M, ‖f y‖ ≤ c) :
    ‖rule M x f‖ ≤ Real.sqrt 3 * c := by
  classical
  change ‖(∑ r : Fin (4 * M), kernel M M (3 * M) (x - gridPoint (4 * M) r) *
    f (gridPoint (4 * M) r)) / ((M : ℂ) * ((4 * M : ℕ) : ℂ))‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r : Fin (4 * M), ‖kernel M M (3 * M) (x - gridPoint (4 * M) r)‖ * c := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf _ (Finset.mem_image_of_mem _ hr)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]
    _ ≤ (Real.sqrt 3 * ((M : ℝ) * ((4 * M : ℕ) : ℝ))) * c :=
      mul_le_mul_of_nonneg_right (kernel_mass hM x) hc
    _ = _ := by ring

/-- An integer stability factor convenient for tensor products. -/
theorem rule_bound_two {M : ℕ} (hM : 0 < M) (x : UnitAddCircle)
    (f : UnitAddCircle → ℂ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ y ∈ nodes M, ‖f y‖ ≤ c) :
    ‖rule M x f‖ ≤ 2 * c := by
  apply (rule_bound_sqrt_three hM x f hc hf).trans
  exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) hc

theorem rule_bound {M : ℕ} (hM : 0 < M) (x : UnitAddCircle)
    (f : UnitAddCircle → ℂ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ y ∈ nodes M, ‖f y‖ ≤ c) :
    ‖rule M x f‖ ≤ 3 * c := by
  exact (rule_bound_two hM x f hc hf).trans (mul_le_mul_of_nonneg_right (by norm_num) hc)

end HyperbolicCross
