import HyperbolicCross.KernelDifference
import HyperbolicCross.EnergyFourier

/-!
# The level simplex

Every admissible character is reproduced on a rectangle inside the
simplex. Summing the differences outside that rectangle gives zero.
-/

open MeasureTheory AddCircle UnitAddTorus Finset

noncomputable section
namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cut (n : ℕ) (t : ι → Finset ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset t).filter fun j => ∑ i, j i ≤ n

def simplex (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (ι → ℕ) :=
  cut n (fun _ => range (n+1))

theorem mem_cut {n : ℕ} {t : ι → Finset ℕ} {j : ι → ℕ} :
    j ∈ cut n t ↔ (∀ i, j i ∈ t i) ∧ ∑ i, j i ≤ n := by
  rw [cut, mem_filter, Fintype.mem_piFinset]

theorem mem_simplex {n : ℕ} {j : ι → ℕ} : j ∈ simplex ι n ↔ ∑ i, j i ≤ n := by
  rw [simplex, mem_cut]
  exact ⟨And.right, fun h => ⟨fun i => mem_range.mpr (Nat.lt_succ_iff.mpr
    ((single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h)), h⟩⟩

theorem simplex_card (n : ℕ) : #(simplex ι n) ≤ (n+1)^Fintype.card ι := by
  apply (card_filter_le _ _).trans
  simp [Fintype.card_piFinset]

theorem coord_le {n : ℕ} {j : ι → ℕ} (hj : j ∈ simplex ι n) (i : ι) : j i ≤ n :=
  (single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (mem_simplex.mp hj)

def depth (d N s : ℕ) := Nat.log 2 N / s + d

theorem depth_upper {N : ℕ} (hN : 1 ≤ N) (d s : ℕ) :
    2 ^ (s*depth d N s) ≤ N * 2 ^ (d*s) := by
  rw [depth, Nat.mul_add, Nat.mul_comm s d, Nat.mul_comm s, pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_mul_le_self (Nat.log 2 N) s)).trans (Nat.pow_log_le_self _ (by omega)))

def firstLevel (s : ℕ) (k : ℤ) := Nat.log 2 (max 1 k.natAbs) / s + 1

theorem firstLevel_covers {s : ℕ} (hs : 1 ≤ s) (k : ℤ) :
    k.natAbs ≤ 2 ^ (s*firstLevel s k) := by
  have ht := Nat.lt_mul_div_succ (Nat.log 2 (max 1 k.natAbs)) hs
  exact (le_max_right _ _).trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
    (Nat.pow_le_pow_right (by omega) ht))

omit [DecidableEq ι] in
theorem levels_fit {s N : ℕ} (hs : 1 ≤ s) {k : ι → ℤ} (hk : Energy.cost k ≤ N) :
    ∑ i, firstLevel s (k i) ≤ depth (Fintype.card ι) N s := by
  have hp : (∑ i, Nat.log 2 (max 1 (k i).natAbs)) ≤ Nat.log 2 N := by
    refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ hk)
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun i _ => Nat.pow_log_le_self 2 (by omega)
  simp only [firstLevel, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, depth]
  refine Nat.add_le_add_right ((Nat.le_div_iff_mul_le hs).mpr ?_) _
  rw [sum_mul]
  exact (sum_le_sum (fun i _ => Nat.div_mul_le_self _ _)).trans hp

def tensor (w : Bool) (s : ℕ) (j : ι → ℕ) (x : ι → UnitAddCircle) :=
  ∏ i, layer w s (j i) (x i)

def signature (w : Bool) (s : ℕ) (j : ι → ℕ) (k : ι → ℤ) :=
  ∏ i, levelSym w s (j i) (k i)

def poly (w : Bool) (s : ℕ) (S : Finset (ι → ℕ)) (x : ι → UnitAddCircle) :=
  ∑ j ∈ S, tensor w s j x

def coeffs (w : Bool) (s : ℕ) (S : Finset (ι → ℕ)) (k : ι → ℤ) :=
  ∑ j ∈ S, signature w s j k

theorem coeffs_low (w : Bool) {s N : ℕ} (hs : 1 ≤ s)
    {k : ι → ℤ} (hk : Energy.cost k ≤ N) :
    coeffs w s (simplex ι (depth (Fintype.card ι) N s)) k = 1 := by
  let t (i : ι) := range (firstLevel s (k i)+1)
  have ht : Fintype.piFinset t ⊆ simplex ι (depth (Fintype.card ι) N s) := by
    intro j hj
    exact mem_simplex.mpr ((sum_le_sum fun i _ =>
      Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hj i))).trans (levels_fit hs hk))
  unfold coeffs
  rw [← sum_subset ht]
  · unfold signature
    rw [← prod_univ_sum t (fun i j => levelSym w s j (k i))]
    refine prod_eq_one fun i _ => ?_
    unfold t levelSym
    rw [inc_sum]
    exact symbol_low _ (firstLevel_covers hs _)
  · intro j _ hj
    rw [Fintype.mem_piFinset] at hj
    obtain ⟨i, hi⟩ := not_forall.mp hj
    have hu : firstLevel s (k i) < j i := Nat.le_of_not_gt (mt mem_range.mpr hi)
    refine prod_eq_zero (mem_univ i) (level_low _ (by omega) ?_)
    exact (firstLevel_covers hs _).trans (by gcongr; omega)

theorem coeffs_range (n : ℕ) (k : ι → ℤ) :
    coeffs false 4 (simplex ι n) k ∈ Set.Icc (0:ℝ) 1 := by
  have hn (j : ι → ℕ) : 0 ≤ signature false 4 j k :=
    prod_nonneg fun _ _ => level_nonneg _ _
  refine ⟨sum_nonneg fun j _ => hn j, ?_⟩
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hn j)).trans
  unfold signature
  rw [← prod_univ_sum (fun _ => range (n+1)) (fun i j => levelSym false 4 j (k i))]
  simp only [levelSym, inc_sum]
  exact prod_le_one₀ (fun i _ => (base_range (4*n) (k i)).1)
    fun i _ => (base_range (4*n) (k i)).2


def extent (d s n : ℕ) := 41^d * 2^(s*n)

omit [DecidableEq ι] in
theorem signature_support (w : Bool) {s n : ℕ} {j : ι → ℕ} (hj : ∑ i, j i ≤ n)
    {k : ι → ℤ} (hk : signature w s j k ≠ 0) : Energy.cost k ≤ extent (Fintype.card ι) s n := by
  have hb (i : ι) : max 1 (k i).natAbs ≤ 41 * 2^(s*j i) := by
    refine max_le (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_
    by_contra! h
    exact hk (prod_eq_zero (mem_univ i) (level_high w h))
  apply (prod_le_prod fun i _ => hb i).trans
  rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, ← mul_sum, extent]
  gcongr

omit [DecidableEq ι] in
theorem tensor_continuous (w : Bool) (s : ℕ) (j : ι → ℕ) :
    Continuous (tensor w s j) :=
  continuous_finsetProd _ fun i _ =>
    (layer_continuous w s (j i)).comp (continuous_apply i)

omit [DecidableEq ι] in
theorem poly_continuous (w : Bool) (s : ℕ) (S : Finset (ι → ℕ)) :
    Continuous (poly w s S) :=
  continuous_finsetSum _ fun j _ => tensor_continuous w s j

theorem tensor_expansion (w : Bool) {s n : ℕ} {j : ι → ℕ} (hj : j ∈ simplex ι n)
    (x : ι → UnitAddCircle) :
    ∑ k ∈ Energy.spectrum ι (extent (Fintype.card ι) s n),
      (signature w s j k : ℂ) * mFourier k x = tensor w s j x := by
  let R := extent (Fintype.card ι) s n
  let B := Fintype.piFinset (fun _ : ι => arc R)
  have sub : Energy.spectrum ι R ⊆ B := by
    intro k hk
    have hu := Energy.mem_spectrum.mp hk
    refine Fintype.mem_piFinset.mpr fun i => mem_arc.mpr ?_
    have hl : max 1 (k i).natAbs ≤ Energy.cost k :=
      single_le_prod (fun j _ => le_max_left 1 (k j).natAbs) (mem_univ i)
    omega
  have eq : ∀ i, ∑ k ∈ arc R, (levelSym w s (j i) k : ℂ)*fourier k (x i)
      = layer w s (j i) (x i) := by
    intro i
    apply level_expansion
    have hi : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    unfold R extent
    exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < 41) hi)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (coord_le hj _)))
  rw [sum_subset sub]
  · unfold tensor
    simp_rw [← eq]
    rw [prod_univ_sum (fun _ : ι => arc R)
      (fun i k => (levelSym w s (j i) k : ℂ) * fourier k (x i))]
    simp only [signature, Complex.ofReal_prod, prod_mul_distrib, mFourier, ContinuousMap.coe_mk]
    rfl
  · intro k _ h
    have hz : signature w s j k = 0 := by
      by_contra hn
      exact h (Energy.mem_spectrum.mpr (signature_support w (mem_simplex.mp hj) hn))
    rw [hz, Complex.ofReal_zero, zero_mul]

theorem poly_expansion (w : Bool) {s n : ℕ} {S : Finset (ι → ℕ)} (hS : S ⊆ simplex ι n)
    (x : ι → UnitAddCircle) :
    ∑ k ∈ Energy.spectrum ι (extent (Fintype.card ι) s n),
      (coeffs w s S k : ℂ) * mFourier k x = poly w s S x := by
  simp only [coeffs, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ hj => tensor_expansion w (hS hj) x

end HyperbolicCross.Kernel
