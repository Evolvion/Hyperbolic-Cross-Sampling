import HyperbolicCross.KernelAction
import HyperbolicCross.LocalBands
import HyperbolicCross.LocalSplit

/-!
# Local gain for the action on the bounded data

Partition the simplex into the box below the local scale and the bands grouped
by the first coordinate that exceeds its local scale. Fixing this coordinate
saves one power in the integral bound, and local orthogonality costs only the
square root of the number of bands.
-/

open MeasureTheory UnitAddTorus Finset
noncomputable section
namespace HyperbolicCross.Kernel

variable {d n h N : ℕ} {g : (Fin d → UnitAddCircle) → ℂ} {a : Fin d → ℕ}

/-- The levels satisfying the local bound on the first r coordinates. -/
def gainPrefix (n : ℕ) (a : Fin d → ℕ) (r : ℕ) : Finset (Fin d → ℕ) :=
  (simplex (Fin d) n).filter fun j => ∀ l : Fin d, l.val < r → j l ≤ a l

theorem gainPrefix_zero (n : ℕ) (a : Fin d → ℕ) :
    gainPrefix n a 0 = simplex (Fin d) n := by
  simp [gainPrefix]

theorem gainBox_subset (ha : a ∈ simplex (Fin d) n) :
    (Fintype.piFinset fun i => range (a i+1)) ⊆ simplex (Fin d) n := by
  intro j hj
  apply mem_simplex.mpr
  exact (sum_le_sum (fun i _ => Nat.le_of_lt_succ
    (mem_range.mp (Fintype.mem_piFinset.mp hj i)))).trans (mem_simplex.mp ha)

theorem gainPrefix_last (ha : a ∈ simplex (Fin d) n) :
    gainPrefix n a d = Fintype.piFinset fun i => range (a i+1) := by
  ext j
  rw [gainPrefix, mem_filter]
  constructor
  · intro hj
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (hj.2 i i.isLt))
  · intro hj
    exact ⟨gainBox_subset ha hj, fun i _ =>
      Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hj i))⟩

theorem gainPrefix_succ (n : ℕ) (a : Fin d → ℕ) (i : Fin d) :
    gainPrefix n a (i.val+1) = (gainPrefix n a i.val).filter fun j => j i ≤ a i := by
  ext j
  simp only [gainPrefix, mem_filter]
  constructor
  · rintro ⟨hj, hp⟩
    exact ⟨⟨hj, fun l hl => hp l (by omega)⟩, hp i (by omega)⟩
  · rintro ⟨⟨hj, hp⟩, hi⟩
    refine ⟨hj, fun l hl => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | heq
    · exact hp l hlt
    · exact (Fin.ext heq).symm ▸ hi

/-- Only one level remains in the first coordinate that exceeds its cap. -/
def gainAxes (n : ℕ) (a : Fin d → ℕ) (i : Fin d) (u : ℕ) (l : Fin d) : Finset ℕ :=
  if l = i then (if a i ≤ u then {u+1} else ∅)
  else if l.val < i.val then range (a l+1) else range (n+1)

def gainSlice (n : ℕ) (a : Fin d → ℕ) (i : Fin d) (u : ℕ) :=
  cut n (gainAxes n a i u)

theorem gainSlice_subset (n : ℕ) (a : Fin d → ℕ) (i : Fin d) (u : ℕ) :
    gainSlice n a i u ⊆ simplex (Fin d) n :=
  fun _ hj => mem_simplex.mpr (mem_cut.mp hj).2

theorem gainSlice_level {j : Fin d → ℕ} {i : Fin d} {u : ℕ}
    (hj : j ∈ gainSlice n a i u) : a i ≤ u ∧ j i = u+1 := by
  have hi := (mem_cut.mp hj).1 i
  by_cases hu : a i ≤ u
  · exact ⟨hu, by simpa [gainAxes, hu] using hi⟩
  · simp [gainAxes, hu] at hi

theorem gainSlice_fiber (n : ℕ) (a : Fin d → ℕ) (i : Fin d) (u : ℕ) :
    gainSlice n a i u =
      ((gainPrefix n a i.val).filter fun j => ¬ j i ≤ a i).filter fun j => j i - 1 = u := by
  ext j
  simp only [gainPrefix, mem_filter]
  constructor
  · intro hj
    obtain ⟨hu, hi⟩ := gainSlice_level hj
    refine ⟨⟨⟨gainSlice_subset n a i u hj, fun l hl => ?_⟩, by omega⟩, by omega⟩
    have hne : l ≠ i := by omega
    simpa [gainAxes, hne, hl, Nat.lt_succ_iff] using (mem_cut.mp hj).1 l
  · rintro ⟨⟨⟨hj, hp⟩, hi⟩, hu⟩
    refine mem_cut.mpr ⟨fun l => ?_, mem_simplex.mp hj⟩
    by_cases hli : l = i
    · subst l
      have hau : a i ≤ u := by omega
      simp [gainAxes, hau, show j i = u+1 by omega]
    by_cases hl : l.val < i.val
    · simpa [gainAxes, hli, hl, Nat.lt_succ_iff] using hp l hl
    · simpa [gainAxes, hli, hl, Nat.lt_succ_iff] using coord_le hj l


/-- The levels which leave one prefix are exactly its high bands. -/
theorem gainSlice_sum {G : Type*} [AddCommGroup G] (n : ℕ) (a : Fin d → ℕ)
    (i : Fin d) (f : (Fin d → ℕ) → G) :
    (∑ u ∈ range n, ∑ j ∈ gainSlice n a i u, f j) =
      (∑ j ∈ gainPrefix n a i.val, f j) - ∑ j ∈ gainPrefix n a (i.val+1), f j := by
  let s := (gainPrefix n a i.val).filter fun j => ¬ j i ≤ a i
  have hm : ∀ j ∈ s, j i - 1 ∈ range n := by
    intro j hj
    obtain ⟨hp, hi⟩ := mem_filter.mp hj
    have hu := coord_le (mem_filter.mp hp).1 i
    exact mem_range.mpr (by omega)
  simp_rw [gainSlice_fiber]
  rw [sum_fiberwise_of_maps_to (s := s) (t := range n) (g := fun j => j i - 1) hm f, gainPrefix_succ,
    eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

theorem gainPartition {G : Type*} [AddCommGroup G] (ha : a ∈ simplex (Fin d) n)
    (f : (Fin d → ℕ) → G) :
    (∑ j ∈ simplex (Fin d) n, f j) =
      (∑ j ∈ Fintype.piFinset (fun l => range (a l+1)), f j) +
      ∑ i, ∑ u ∈ range n, ∑ j ∈ gainSlice n a i u, f j := by
  let B (r : ℕ) := ∑ j ∈ gainPrefix n a r, f j
  simp_rw [gainSlice_sum]
  rw [Fin.sum_univ_eq_sum_range (fun r => B r - B (r+1)), sum_range_sub' B]
  simp only [B, gainPrefix_zero, gainPrefix_last ha, add_sub_cancel]

theorem act_as_sum (w : Bool) (s : ℕ) (S : Finset (Fin d → ℕ))
    (hg : Integrable g (torusMeasure (Fin d))) :
    act w s S g = ∑ j ∈ S, act w s {j} g := by
  funext x
  simp only [act, poly, Finset.sum_apply, sum_singleton, sum_mul]
  apply integral_finsetSum
  intro j _
  simpa only [poly, sum_singleton] using poly_integrable w s {j} hg x

theorem gainPartition_act (w : Bool) (hg : Integrable g (torusMeasure (Fin d)))
    (ha : a ∈ simplex (Fin d) n) :
    act w 4 (simplex (Fin d) n) g =
      act w 4 (Fintype.piFinset fun l => range (a l+1)) g +
      ∑ i, ∑ u ∈ range n, act w 4 (gainSlice n a i u) g := by
  have hs (i : Fin d) (u : ℕ) := act_as_sum w 4 (gainSlice n a i u) hg
  rw [act_as_sum w 4 (simplex (Fin d) n) hg,
    act_as_sum w 4 (Fintype.piFinset fun l => range (a l+1)) hg]
  simp_rw [hs]
  exact gainPartition ha (fun j => act w 4 {j} g)


/-- Nonzero coefficients of a slice force its high and low frequency cutoffs. -/
theorem gainSlice_band (w : Bool) (n : ℕ) (a : Fin d → ℕ) (i : Fin d) (u : ℕ)
    (hg : Integrable g (torusMeasure (Fin d))) :
    act w 4 (gainSlice n a i u) g ∈ bandSpace a i u := by
  rw [act_eq_multiplier w 4 (gainSlice_subset n a i u) hg, Energy.multiplier_eq_sum]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  by_cases hk : coeffs w 4 (gainSlice n a i u) k = 0
  · simp [hk]
  unfold coeffs at hk
  obtain ⟨j, hj, hsig⟩ := exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨hu, hi⟩ := gainSlice_level hj
  have hn : levelSym w 4 (j i) (k i) ≠ 0 :=
    fun h => hsig (prod_eq_zero (mem_univ i) h)
  rw [hi] at hn
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hu, ?_, ?_, rfl⟩)
  · exact lt_of_not_ge (fun h => hn (level_low w (Nat.succ_pos u) (by simpa using h)))
  · exact le_of_not_gt (fun h => hn (level_high w h))

theorem gainSlice_integral (hd : 2 ≤ d) (w : Bool) (ha : a ∈ simplex (Fin d) n)
    (i : Fin d) (u : ℕ) :
    (∫ x, ‖poly w 4 (gainSlice n a i u) x‖ ∂torusMeasure (Fin d)) ≤
      ((n:ℝ)+1)^(d-2) * 88^d := by
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨l, hl⟩ := exists_ne i
  have ht : ∃ m : ℕ, gainAxes n a i u l = range (m+1) := by
    refine ⟨if l.val < i.val then a l else n, ?_⟩
    by_cases hli : l.val < i.val <;> simp [gainAxes, hl, hli]
  have hi : (gainAxes n a i u i).card ≤ 1 := by
    by_cases hu : a i ≤ u <;> simp [gainAxes, hu]
  have hs : ∀ j, (gainAxes n a i u j).card ≤ n+1 := by
    intro j
    by_cases hji : j = i
    · subst j
      exact hi.trans (Nat.succ_pos n)
    by_cases hj : j.val < i.val
    · simpa [gainAxes, hji, hj] using coord_le ha j
    · simp [gainAxes, hji, hj]
  simpa only [gainSlice, Fintype.card_fin] using poly_integral_fixed w 4 n (Ne.symm hl) ht hi hs

theorem gainSlice_le (hd : 2 ≤ d) (w : Bool) (ha : a ∈ simplex (Fin d) n)
    (i : Fin d) (u : ℕ) (hg : Integrable g (torusMeasure (Fin d)))
    (hb : ∀ᵐ x ∂torusMeasure (Fin d), ‖g x‖ ≤ 1) (x : Fin d → UnitAddCircle) :
    ‖act w 4 (gainSlice n a i u) g x‖ ≤ ((n:ℝ)+1)^(d-2) * 88^d := by
  apply (act_le w 4 _ hg hb x).trans
  rw [mul_one]
  exact gainSlice_integral hd w ha i u


/-- Local gain at any even moment. The box is bounded independently of n. -/
theorem local_gain_levels {k : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) (w : Bool)
    (hg : Integrable g (torusMeasure (Fin d)))
    (hb : ∀ᵐ x ∂torusMeasure (Fin d), ‖g x‖ ≤ 1) (ha : a ∈ simplex (Fin d) n)
    (z : Fin d → UnitAddCircle) :
    localNorm (2*k) a z (act w 4 (simplex (Fin d) n) g) ≤
      88^d + (d:ℝ) * (localBandConstant k * Real.sqrt n * (((n:ℝ)+1)^(d-2) * 88^d)) := by
  let B := Fintype.piFinset fun l => range (a l+1)
  let G (i : Fin d) (u : ℕ) := act w 4 (gainSlice n a i u) g
  let F (i : Fin d) := ∑ u ∈ range n, G i u
  let A := ((n:ℝ)+1)^(d-2) * 88^d
  have hp : 1 ≤ 2*k := by omega
  have hc : Continuous (act w 4 B g) := act_continuous w 4 (gainBox_subset ha) hg
  have hbox : localNorm (2*k) a z (act w 4 B g) ≤ 88^d := by
    refine localNorm_le hp a z (by positivity) hc (fun x => ?_)
    apply (act_le w 4 B hg hb x).trans
    rw [mul_one]
    simpa only [B, Fintype.card_fin] using box_integral w 4 a
  have hF (i : Fin d) (_ : i ∈ univ) : Continuous (F i) := by
    have hc' (u : ℕ) (_ : u ∈ range n) : Continuous (G i u) :=
      band_continuous (gainSlice_band w n a i u hg)
    simpa only [F, ← Finset.sum_apply] using continuous_finsetSum _ hc'
  have hsum : Continuous (∑ i, F i) := by
    simpa only [← Finset.sum_apply] using continuous_finsetSum _ hF
  have he (i : Fin d) (_ : i ∈ univ) :
      localNorm (2*k) a z (F i) ≤ localBandConstant k * Real.sqrt n * A :=
    bands_local (g := G i) hk (show 0 ≤ A by unfold A; positivity) a z i
      (fun u _ => gainSlice_band w n a i u hg) (fun u _ => gainSlice_le hd w ha i u hg hb)
  rw [gainPartition_act w hg ha]
  apply (localNorm_add hp a z hc hsum).trans
  refine add_le_add hbox ((localNorm_sum hp a z univ F hF).trans ?_)
  apply (sum_le_sum he).trans
  simp only [A, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]


def gainConstant (h : ℕ) : ℝ :=
  88^(h+1) + ((h+1:ℕ):ℝ) * localBandConstant (32*(h+1)) * 88^(h+1) *
    (((h+1:ℕ):ℝ)+1)^((h:ℝ)-1/2)

theorem one_le_gainConstant (h : ℕ) : 1 ≤ gainConstant h := by
  have hc := localBandConstant_nonneg (32*(h+1))
  unfold gainConstant
  exact one_le_pow₀ (by norm_num) |>.trans (le_add_of_nonneg_right (by positivity))

theorem gain_height (hh : 1 ≤ h) (d N : ℕ) :
    Real.sqrt (depth d N 4) * ((depth d N 4:ℝ)+1)^(h-1) ≤
      ((d:ℝ)+1)^((h:ℝ)-1/2) * (Volume.height N)^((h:ℝ)-1/2) := by
  have hH : 1 ≤ Volume.height N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hH' : 0 < Volume.height N := one_pos.trans_le hH
  let L := ((d:ℝ)+1) * Volume.height N
  have hL : 0 < L := by unfold L; positivity
  have hb : (depth d N 4:ℝ)+1 ≤ L := depth_height d N 4
  have he : (1:ℝ)/2 + ((h-1:ℕ):ℝ) = (h:ℝ)-1/2 := by
    rw [Nat.cast_sub hh, Nat.cast_one]
    ring
  calc
    _ ≤ Real.sqrt L * L^(h-1) := mul_le_mul
      (Real.sqrt_le_sqrt ((le_add_of_nonneg_right zero_le_one).trans hb))
      (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = L ^ ((h:ℝ)-1/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hL, he]
    _ = _ := Real.mul_rpow (by positivity) hH'.le

/-- Uniform local moment bound for either kernel applied to bounded data. -/
theorem local_gain {g : (Fin (h+1) → UnitAddCircle) → ℂ} {a : Fin (h+1) → ℕ}
    (hh : 1 ≤ h) (w : Bool) (hg : Integrable g (torusMeasure (Fin (h+1))))
    (hb : ∀ᵐ x ∂torusMeasure (Fin (h+1)), ‖g x‖ ≤ 1)
    (ha : a ∈ simplex (Fin (h+1)) (depth (h+1) N 4)) (z : Fin (h+1) → UnitAddCircle) :
    localNorm (64*(h+1)) a z (act w 4 (simplex (Fin (h+1)) (depth (h+1) N 4)) g) ≤
      gainConstant h * Volume.height N ^ ((h:ℝ)-1/2) := by
  rw [show 64*(h+1) = 2*(32*(h+1)) by ring]
  apply (local_gain_levels (by omega : 1 ≤ 32*(h+1)) (by omega) w hg hb ha z).trans
  have hH : 1 ≤ Volume.height N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he : 0 ≤ (h:ℝ)-1/2 := by
    have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
    linarith
  have hc := localBandConstant_nonneg (32*(h+1))
  rw [gainConstant, add_mul, show h+1-2 = h-1 by omega]
  apply add_le_add (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hH he))
  have hb' := mul_le_mul_of_nonneg_left (gain_height hh (h+1) N)
    (show 0 ≤ ((h+1:ℕ):ℝ) * localBandConstant (32*(h+1)) * 88^(h+1) by positivity)
  convert hb' using 1 <;> ring

end HyperbolicCross.Kernel
