import HyperbolicCross.KernelSimplex

/-!
# Simultaneous integral and pointwise bounds

In the integral estimate, summing in one free axis removes a power of
the depth. The same identity handles a band with one other axis fixed.
-/

open MeasureTheory AddCircle Finset Function

noncomputable section
namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem poly_bound {s n : ℕ} (hs : 1 ≤ s) {S : Finset (ι → ℕ)} (hS : S ⊆ simplex ι n)
    (x : ι → UnitAddCircle) :
    ‖poly true s S x‖ ≤ 22528 ^ Fintype.card ι * 2^(s*n) := by
  let v (i : ι) (j : ℕ) := ‖layer true s j (x i)‖ / 2^(s*j)
  have hn (i : ι) (j : ℕ) : 0 ≤ v i j := by unfold v; positivity
  have ht (j : ι → ℕ) (hj : j ∈ S) :
      ‖tensor true s j x‖ ≤ (∏ i, v i (j i)) * 2^(s*n) := by
    calc
      _ = (∏ i, v i (j i)) * 2^(s*∑ i, j i) := by
        unfold v tensor
        rw [norm_prod, prod_div_distrib, prod_pow_eq_pow_sum, ← mul_sum,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left _ (mem_simplex.mp (hS hj)))) (prod_nonneg fun i _ => hn _ _)
  apply (norm_sum_le _ _).trans ((sum_le_sum ht).trans ?_)
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hsub : S ⊆ Fintype.piFinset (fun _ : ι => range (n+1)) :=
    hS.trans (filter_subset _ _)
  apply (sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => prod_nonneg (fun i _ => hn _ _))).trans
  rw [← prod_univ_sum (fun _ : ι => range (n+1)) v]
  have hh (i : ι) : ∑ j ∈ range (n+1), v i j ≤ 22528 := layer_sum hs n (x i)
  simpa only [prod_const, card_univ] using
    prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg (fun j _ => hn i j)) (fun i _ => hh i)


omit [DecidableEq ι] in
theorem product_integral (g : ι → UnitAddCircle → ℂ)
    (hg : ∀ i, (∫ x, ‖g i x‖ ∂haarAddCircle) ≤ 88) :
    (∫ x, ‖∏ i, g i (x i)‖ ∂torusMeasure ι) ≤ 88^Fintype.card ι := by
  simp only [norm_prod, torusMeasure]
  rw [integral_fintype_prod_eq_prod (fun i x => ‖g i x‖)]
  simpa only [prod_const, card_univ] using prod_le_prod₀ (s := univ)
    (fun i _ => integral_nonneg (μ := haarAddCircle) (fun x => norm_nonneg (g i x)))
    (fun i _ => hg i)

theorem box_integral (w : Bool) (s : ℕ) (a : ι → ℕ) :
    (∫ x, ‖poly w s (Fintype.piFinset fun i => range (a i+1)) x‖ ∂torusMeasure ι)
      ≤ 88^Fintype.card ι := by
  have he (x : ι → UnitAddCircle) :
      poly w s (Fintype.piFinset fun i => range (a i+1)) x = ∏ i, window w (s*a i) (x i) := by
    unfold poly tensor
    rw [← prod_univ_sum (fun i => range (a i+1)) (fun i j => layer w s j (x i))]
    simp only [layer, inc_sum]
  simp_rw [he]
  exact product_integral (fun i => window w (s*a i)) fun i =>
    (window_integral _ _).trans (by norm_num)


def base (t : ι → Finset ℕ) (i : ι) : ι → Finset ℕ := update t i {0}

theorem reset_mem {n : ℕ} {t : ι → Finset ℕ} {j : ι → ℕ} (hj : j ∈ cut n t) (i : ι) :
    update j i 0 ∈ cut n (base t i) := by
  obtain ⟨hb, ha⟩ := mem_cut.mp hj
  apply mem_cut.mpr
  constructor
  · intro l
    by_cases h : l = i
    · simp [base, h]
    · simpa only [base, update_of_ne h] using hb l
  · exact (sum_le_sum (fun l _ => show update j i 0 l ≤ j l by
      by_cases h : l = i <;> simp [h])).trans ha

theorem fiber_eq {n a : ℕ} {t : ι → Finset ℕ} {i : ι} (ht : t i = range (a+1))
    {u : ι → ℕ} (hu : u ∈ cut n (base t i)) {j : ι → ℕ} :
    (j ∈ cut n t ∧ update j i 0 = u) ↔
      (j i ∈ range (min a (n - ∑ l, u l) + 1) ∧ update u i (j i) = j) := by
  obtain ⟨hb, ha⟩ := mem_cut.mp hu
  have hz : u i = 0 := by simpa [base] using hb i
  have hh : ∑ l, update u i (j i) l = j i + ∑ l, u l := by
    have hh := sum_update_of_mem (mem_univ i) u (u i)
    rw [update_eq_self, hz, zero_add] at hh
    rw [sum_update_of_mem (mem_univ i), ← hh]
  rw [mem_cut, mem_range, Nat.lt_succ_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hc, hd⟩, h⟩
    have hj : update u i (j i) = j := by rw [← h, update_idem, update_eq_self]
    rw [hj] at hh
    have hji := hc i
    rw [ht, mem_range] at hji
    exact ⟨⟨by omega, by omega⟩, hj⟩
  · rintro ⟨⟨hc, hd⟩, hj⟩
    rw [hj] at hh
    refine ⟨⟨fun l => ?_, by omega⟩, ?_⟩
    · by_cases h : l = i
      · rw [h, ht, mem_range]; omega
      · have he := hb l
        simp only [base, update_of_ne h] at he
        rw [← hj, update_of_ne h]
        exact he
    · rw [← hj, update_idem, ← hz, update_eq_self]


def row (w : Bool) (s : ℕ) (u : ι → ℕ) (i : ι) (m : ℕ) (l : ι) :=
  if l = i then window w (s*m) else layer w s (u l)

omit [Fintype ι] in
theorem row_continuous (w : Bool) (s : ℕ) (u : ι → ℕ) (i : ι) (m : ℕ) (l : ι) :
    Continuous (row w s u i m l) := by
  unfold row
  split
  · exact window_continuous _ _
  · exact layer_continuous _ _ _

theorem poly_rows (w : Bool) (s n : ℕ) {t : ι → Finset ℕ} {a : ℕ} {i : ι}
    (ht : t i = range (a+1)) (x : ι → UnitAddCircle) :
    poly w s (cut n t) x = ∑ u ∈ cut n (base t i),
      ∏ l, row w s u i (min a (n - ∑ l, u l)) l (x l) := by
  unfold poly
  rw [← sum_fiberwise_of_maps_to (g := fun j => update j i 0) (t := cut n (base t i))
    (fun j hj => reset_mem hj i)]
  refine sum_congr rfl fun u hu => ?_
  let m := min a (n - ∑ l, u l)
  have he : ∑ j ∈ cut n t with update j i 0 = u, tensor w s j x =
      ∑ v ∈ range (m+1), tensor w s (update u i v) x := by
    have hji (j : ι → ℕ) (hj : j ∈ (cut n t).filter fun l => update l i 0 = u) :
        j i ∈ range (m+1) ∧ update u i (j i) = j := by
      rw [mem_filter, fiber_eq ht hu] at hj
      exact hj
    refine sum_nbij' (fun j : ι → ℕ => j i) (fun v => update u i v)
      (fun j hj => (hji j hj).1) ?_ (fun j hj => (hji j hj).2)
      (fun v _ => update_self _ _ _) ?_
    · intro v hv
      apply mem_filter.mpr
      rw [fiber_eq ht hu, update_self]
      exact ⟨hv, rfl⟩
    · intro j hj
      rw [(hji j hj).2]
  rw [he, ← mul_prod_erase _ _ (mem_univ i)]
  have hx (v : ℕ) :
      tensor w s (update u i v) x = layer w s v (x i) *
        ∏ l ∈ univ.erase i, row w s u i m l (x l) := by
    unfold tensor
    rw [← mul_prod_erase _ _ (mem_univ i), update_self]
    congr 1
    refine prod_congr rfl fun l hl => ?_
    simp only [row, update_of_ne (mem_erase.mp hl).1, ite_eq_right_iff.mpr (fun h => ((mem_erase.mp hl).1 h).elim)]
  simp_rw [hx]
  rw [← sum_mul]
  simp only [layer, inc_sum, row, ↓reduceIte, m]


theorem poly_integral_cut (w : Bool) (s n : ℕ) {t : ι → Finset ℕ} {a : ℕ} {i : ι}
    (ht : t i = range (a+1)) :
    (∫ x, ‖poly w s (cut n t) x‖ ∂torusMeasure ι) ≤
      (∏ l ∈ univ.erase i, ((t l).card : ℝ)) * 88^Fintype.card ι := by
  let S := cut n (base t i)
  let g (u : ι → ℕ) := row w s u i (min a (n - ∑ l, u l))
  let v (u : ι → ℕ) (x : ι → UnitAddCircle) := ‖∏ l, g u l (x l)‖
  have hi (u : ι → ℕ) (_ : u ∈ S) : Integrable (v u) (torusMeasure ι) :=
    (continuous_finsetProd _ fun l _ =>
      (row_continuous _ _ _ _ _ _).comp (continuous_apply l)).norm.integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hc : S.card ≤ ∏ l ∈ univ.erase i, (t l).card := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i)]
    simp only [base, update_self, card_singleton, one_mul]
    exact prod_congr rfl fun l hl => by rw [update_of_ne (mem_erase.mp hl).1]
  apply (integral_mono ((poly_continuous _ _ _).norm.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_finsetSum S hi) ?_).trans
  · rw [integral_finsetSum S hi]
    have hb (u : ι → ℕ) (_ : u ∈ S) : (∫ x, v u x ∂torusMeasure ι) ≤ 88^Fintype.card ι := by
      apply product_integral (g u)
      intro l
      unfold g row
      split
      · exact (window_integral _ _).trans (by norm_num)
      · exact layer_integral _ _ _
    apply (sum_le_sum hb).trans
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hc
  · intro x
    dsimp only
    rw [poly_rows w s n ht]
    exact norm_sum_le _ _

theorem poly_integral (w : Bool) (s n : ℕ) [Nonempty ι] :
    (∫ x, ‖poly w s (simplex ι n) x‖ ∂torusMeasure ι) ≤
      ((n:ℝ)+1)^(Fintype.card ι-1) * 88^Fintype.card ι := by
  let i := Classical.arbitrary ι
  simpa only [simplex, card_range, Nat.cast_add, Nat.cast_one, prod_const,
    card_erase_of_mem (mem_univ i), card_univ] using
    poly_integral_cut w s n (i := i) (a := n) (t := fun _ => range (n+1)) rfl

theorem poly_integral_fixed (w : Bool) (s n : ℕ) {t : ι → Finset ℕ} {i l : ι}
    (hne : i ≠ l) (ht : ∃ a : ℕ, t l = range (a+1)) (hi : (t i).card ≤ 1)
    (hts : ∀ j, (t j).card ≤ n+1) :
    (∫ x, ‖poly w s (cut n t) x‖ ∂torusMeasure ι) ≤
      ((n:ℝ)+1)^(Fintype.card ι-2) * 88^Fintype.card ι := by
  obtain ⟨a, ha⟩ := ht
  apply (poly_integral_cut w s n ha).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hm : i ∈ (univ : Finset ι).erase l := mem_erase.mpr ⟨hne, mem_univ _⟩
  rw [← mul_prod_erase _ _ hm]
  apply (mul_le_of_le_one_left (by positivity) (show ((t i).card:ℝ) ≤ 1 by exact_mod_cast hi)).trans
  have hx (j : ι) : ((t j).card:ℝ) ≤ n+1 := by exact_mod_cast hts j
  simpa only [prod_const, card_erase_of_mem hm, card_erase_of_mem (mem_univ l),
    card_univ, Nat.sub_sub] using prod_le_prod₀ (s := (univ.erase l).erase i)
      (fun j _ => Nat.cast_nonneg _) (fun j _ => hx j)

end HyperbolicCross.Kernel
