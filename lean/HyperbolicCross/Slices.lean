import HyperbolicCross.UpperGrid
import HyperbolicCross.Atoms

/-!
# Sampling one coordinate of a hyperbolic cross

Successive differences of the circle rules annihilate low modes. Each surviving
mode pays for a factor of the frequency product in the first coordinate, leaving
a smaller cross on the remaining coordinates.
-/

open UnitAddTorus

noncomputable section

namespace HyperbolicCross

/-- Adjoin a first coordinate to a torus point. -/
def assemble {ι : Type} (x : UnitAddCircle) (y : ι → UnitAddCircle) :
    Option ι → UnitAddCircle := fun i => Option.elim i x y

/-- The initial rule and successive differences at geometrically increasing bandwidths. -/
def diffRule (b : ℕ) : ℕ → UnitAddCircle → (UnitAddCircle → ℂ) →ₗ[ℂ] ℂ
  | 0, x => rule 1 x
  | j + 1, x => rule (b ^ (j + 1)) x - rule (b ^ j) x

/-- The union of the two grids used by a difference. -/
def diffNodes (b j : ℕ) : Finset UnitAddCircle := by
  classical
  exact nodes (b ^ j) ∪ nodes (b ^ (j - 1))

theorem diffNodes_card {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    (diffNodes b j).card ≤ 8 * b ^ j := by
  classical
  unfold diffNodes
  refine (Finset.card_union_le _ _).trans ?_
  have h := Nat.pow_le_pow_right (n := b) (by omega) (Nat.sub_le j 1)
  have hc := nodes_card (b ^ j)
  have hc' := nodes_card (b ^ (j - 1))
  omega

/-- Stability is at most twice that of the univariate grid. -/
theorem diffRule_bound_sqrt_three {b : ℕ} (hb : 2 ≤ b) (j : ℕ) (x : UnitAddCircle)
    (f : UnitAddCircle → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y ∈ diffNodes b j, ‖f y‖ ≤ c) :
    ‖diffRule b j x f‖ ≤ (2 * Real.sqrt 3) * c := by
  classical
  have hb' : 0 < b := by omega
  have hf₁ (y) (hy : y ∈ nodes (b ^ j)) := hf y (Finset.mem_union_left _ hy)
  have hf₂ (y) (hy : y ∈ nodes (b ^ (j - 1))) := hf y (Finset.mem_union_right _ hy)
  have h₁ := rule_bound_sqrt_three (pow_pos hb' j) x f hc hf₁
  rw [mul_assoc, two_mul]
  cases j with
  | zero =>
    rw [diffRule]
    rw [pow_zero] at h₁
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  | succ j =>
    rw [diffRule, LinearMap.sub_apply]
    exact (norm_sub_le _ _).trans
      (add_le_add h₁ (rule_bound_sqrt_three (pow_pos hb' j) x f hc hf₂))

theorem diffRule_bound_four {b : ℕ} (hb : 2 ≤ b) (j : ℕ) (x : UnitAddCircle)
    (f : UnitAddCircle → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y ∈ diffNodes b j, ‖f y‖ ≤ c) : ‖diffRule b j x f‖ ≤ 4 * c := by
  apply (diffRule_bound_sqrt_three hb j x f hc hf).trans
  have h : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  exact mul_le_mul_of_nonneg_right (by linarith) hc

theorem diffRule_bound {b : ℕ} (hb : 2 ≤ b) (j : ℕ) (x : UnitAddCircle)
    (f : UnitAddCircle → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y ∈ diffNodes b j, ‖f y‖ ≤ c) : ‖diffRule b j x f‖ ≤ 6 * c := by
  exact (diffRule_bound_four hb j x f hc hf).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hc)

/-- The finite sequence of differences telescopes to the finest rule. -/
theorem diffRule_sum (b P : ℕ) (x : UnitAddCircle) (g : UnitAddCircle → ℂ) :
    (∑ j ∈ Finset.range (P + 1), diffRule b j x g) = rule (b ^ P) x g := by
  induction P with
  | zero => simp [diffRule]
  | succ P ih =>
    rw [Finset.sum_range_succ, ih, diffRule, LinearMap.sub_apply, add_sub_cancel]

private theorem diffRule_vanish {b : ℕ} (hb : 2 ≤ b) (j : ℕ) (x : UnitAddCircle)
    {k : ℤ} (hk : k.natAbs ≤ b ^ j) :
    diffRule b (j + 1) x (fun t => fourier k t) = 0 := by
  have hb' : 0 < b := by omega
  have hk' := hk.trans (Nat.pow_le_pow_right hb' (Nat.le_succ j))
  rw [diffRule, LinearMap.sub_apply, rule_mode (pow_pos hb' _) hk',
    rule_mode (pow_pos hb' _) hk, sub_self]

variable {ι : Type} [Fintype ι]

theorem mFourier_assemble (k : Option ι → ℤ) (x : UnitAddCircle)
    (y : ι → UnitAddCircle) :
    mFourier k (assemble x y) = fourier (k none) x * mFourier (fun i => k (some i)) y := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_option, assemble,
    Option.elim_none, Option.elim_some]

/-- Apply a linear sampling rule to the first coordinate alone. -/
private def applyFirst (D : (UnitAddCircle → ℂ) →ₗ[ℂ] ℂ) :
    ((Option ι → UnitAddCircle) → ℂ) →ₗ[ℂ] ((ι → UnitAddCircle) → ℂ) where
  toFun f y := D (fun t => f (assemble t y))
  map_add' f g := by
    funext y
    exact D.map_add (fun t => f (assemble t y)) (fun t => g (assemble t y))
  map_smul' c f := by
    funext y
    exact D.map_smul c (fun t => f (assemble t y))

private theorem applyFirst_mode (D : (UnitAddCircle → ℂ) →ₗ[ℂ] ℂ) (k : Option ι → ℤ) :
    applyFirst D (fun v => mFourier k v) =
      D (fun t => fourier (k none) t) • (fun y => mFourier (fun i => k (some i)) y) := by
  funext y
  have he : (fun t => mFourier k (assemble t y)) =
      mFourier (fun i => k (some i)) y • (fun t => fourier (k none) t) := by
    funext t
    rw [mFourier_assemble, Pi.smul_apply, smul_eq_mul, mul_comm]
  change D (fun t => mFourier k (assemble t y)) = _
  rw [he, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

variable {b P j : ℕ} {f : (Option ι → UnitAddCircle) → ℂ}

private theorem remaining_budget (hb : 2 ≤ b) (hj : j ≤ P)
    (k : Option ι → ℤ) (hk : (∏ i, max 1 (k i).natAbs) ≤ b ^ P)
    (x : UnitAddCircle) (h : diffRule b j x (fun t => fourier (k none) t) ≠ 0) :
    (∏ i, max 1 (k (some i)).natAbs) ≤ b ^ (P - (j - 1)) := by
  have hfront : b ^ (j - 1) ≤ max 1 (k none).natAbs := by
    cases j with
    | zero => simp
    | succ j =>
      have hlarge : b ^ j < (k none).natAbs :=
        lt_of_not_ge (fun hsmall => h (diffRule_vanish hb j x hsmall))
      exact hlarge.le.trans (le_max_right _ _)
  rw [Fintype.prod_option] at hk
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < b by omega) (j - 1))
  rw [Nat.pow_sub_mul_pow b (by omega), mul_comm]
  exact (Nat.mul_le_mul_right _ hfront).trans hk

/-- A level-j difference leaves a cross on the remaining coordinates with
the budget reduced by j−1 levels. -/
theorem slice_mem (hb : 2 ≤ b) (hj : j ≤ P)
    (hf : f ∈ crossSpace (Option ι) (b ^ P)) (x : UnitAddCircle) :
    (fun y => diffRule b j x (fun t => f (assemble t y))) ∈
      crossSpace ι (b ^ (P - (j - 1))) := by
  change applyFirst (diffRule b j x) f ∈ _
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨k, hk, rfl⟩
    rw [applyFirst_mode]
    by_cases hz : diffRule b j x (fun t => fourier (k none) t) = 0
    · rw [hz, zero_smul]
      exact Submodule.zero_mem _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨fun i => k (some i), remaining_budget hb hj k hk x hz, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a _ _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- The full-bandwidth rule reconstructs every first-coordinate section. -/
theorem rule_exact (hb : 2 ≤ b) (hf : f ∈ crossSpace (Option ι) (b ^ P))
    (x : UnitAddCircle) (y : ι → UnitAddCircle) :
    rule (b ^ P) x (fun t => f (assemble t y)) = f (assemble x y) := by
  change applyFirst (rule (b ^ P) x) f y = _
  unfold crossSpace at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨k, hk, rfl⟩
    rw [Fintype.prod_option] at hk
    have htail : 0 < ∏ i, max 1 (k (some i)).natAbs :=
      Finset.prod_pos (fun i _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hfirst : (k none).natAbs ≤ b ^ P :=
      (le_max_right 1 _).trans ((Nat.le_mul_of_pos_right _ htail).trans hk)
    rw [applyFirst_mode, rule_mode (pow_pos (by omega) P) hfirst, Pi.smul_apply,
      smul_eq_mul]
    exact (mFourier_assemble k x y).symm
  | zero =>
    rw [map_zero]
    rfl
  | add _ _ _ _ hx hy =>
    rw [map_add, Pi.add_apply, Pi.add_apply, hx, hy]
  | smul _ _ _ hx =>
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, hx]

end HyperbolicCross
