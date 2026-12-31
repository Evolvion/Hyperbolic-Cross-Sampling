import HyperbolicCross.CirclePolynomial

/-!
# Sampling a closed subset of the unit circle at equally spaced quantiles

The cumulative length of the set is one-Lipschitz. Thus the displacement
between two quantile points is bounded below by the corresponding observed
length, and the same is true of the complementary arc.
-/

open AddCircle MeasureTheory Set
noncomputable section
namespace HyperbolicCross.Large

variable {G : Set ℝ} {x y q : ℝ} {n : ℕ}

/-- Length in the lifted interval from zero to `x`. -/
def cumulative (G : Set ℝ) (x : ℝ) : ℝ := volume.real (G ∩ Ioc 0 x)

lemma cumulative_zero (G : Set ℝ) : cumulative G 0 = 0 := by simp [cumulative]

lemma cumulative_finite (G : Set ℝ) (x : ℝ) : volume (G ∩ Ioc 0 x) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_right (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma cumulative_mono (G : Set ℝ) : Monotone (cumulative G) := by
  intro x y h
  exact measureReal_mono (inter_subset_inter_right G (Ioc_subset_Ioc_right h))
    (cumulative_finite G y)

lemma cumulative_increment (G : Set ℝ) (h : x ≤ y) :
    cumulative G y ≤ cumulative G x + (y-x) := by
  have hs : G ∩ Ioc 0 y ⊆ (G ∩ Ioc 0 x) ∪ Ioc x y := by
    rintro z ⟨hz,h0,hy⟩
    rcases le_or_gt z x with hx|hx
    · exact Or.inl ⟨hz,h0,hx⟩
    · exact Or.inr ⟨hx,hy⟩
  have hfin : volume (Ioc x y) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  unfold cumulative
  rw [← Real.volume_real_Ioc_of_le h]
  exact (measureReal_mono hs (measure_union_ne_top (cumulative_finite G x) hfin)).trans
    (measureReal_union_le _ _)

lemma cumulative_continuous (G : Set ℝ) : Continuous (cumulative G) := by
  apply (LipschitzWith.of_le_add_mul 1 ?_).continuous
  intro x y
  simp only [NNReal.coe_one, one_mul]
  rcases le_total x y with h|h
  · exact (cumulative_mono G h).trans (le_add_of_nonneg_right dist_nonneg)
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact cumulative_increment G h

/-- A positive cumulative length is attained at a point of the closed set.
Taking the last point of the set before a level handles intervals of constancy. -/
lemma cumulative_attains (hG : IsClosed G) (hy : 0 < y) (hu : y ≤ cumulative G 1) :
    ∃ x ∈ G, x ∈ Icc (0:ℝ) 1 ∧ cumulative G x = y := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc zero_le_one
    (cumulative_continuous G).continuousOn
    (show y ∈ Icc (cumulative G 0) (cumulative G 1) from ⟨by rw [cumulative_zero]; exact hy.le, hu⟩)
  have hn : (G ∩ Ioc 0 z).Nonempty := by
    by_contra h
    unfold cumulative at he
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at he
    exact hy.ne he
  have hn' : (G ∩ Icc 0 z).Nonempty :=
    hn.mono (inter_subset_inter_right G Ioc_subset_Icc_self)
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc.inter_left hG).exists_isGreatest hn'
  refine ⟨x,hx.1,⟨hx.2.1,hx.2.2.trans hz.2⟩, ?_⟩
  have hsub : G ∩ Ioc 0 z ⊆ G ∩ Ioc 0 x := by
    rintro t ⟨ht,hl,hr⟩
    exact ⟨ht,hl,hmax ⟨ht,hl.le,hr⟩⟩
  rw [← he]
  exact le_antisymm (cumulative_mono G hx.2.2) (measureReal_mono hsub (cumulative_finite G x))

/-- The equally spaced parameters `1/n, …, 1`. -/
def tick (i : Fin n) : ℝ := ((i.val:ℝ)+1)/n

lemma tick_mem (i : Fin n) : tick i ∈ Ioc (0:ℝ) 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  unfold tick
  exact ⟨by positivity, (div_le_one (by positivity : 0 < (n:ℝ))).mpr
    (by exact_mod_cast i.isLt)⟩

lemma tick_strict : StrictMono (@tick n) := by
  intro i j h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  exact div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast (show i.val < j.val from h)) _)
    (by positivity : 0 < (n:ℝ))

/-- Both arc-length inequalities needed for the chord comparison. -/
theorem quantile_nodes (hG : IsClosed G) (hq : 0 < q) (hvol : q ≤ cumulative G 1) (n : ℕ) :
    ∃ x : Fin n → ℝ, (∀ i, x i ∈ G) ∧ ∀ i j, i ≤ j →
      q*(tick j - tick i) ≤ x j - x i ∧ x j - x i ≤ q*(tick j - tick i) + (1-q) := by
  have hex (i : Fin n) : ∃ t ∈ G, t ∈ Icc (0:ℝ) 1 ∧ cumulative G t = q*tick i :=
    cumulative_attains hG (mul_pos hq (tick_mem i).1)
      ((mul_le_of_le_one_right hq.le (tick_mem i).2).trans hvol)
  choose x hx hb he using hex
  refine ⟨x,hx,fun i j hij => ?_⟩
  have hxy : x i ≤ x j := by
    rcases hij.eq_or_lt with h|h
    · exact le_of_eq (congrArg x h)
    · apply le_of_not_gt
      intro hji
      have hh := cumulative_mono G hji.le
      rw [he, he] at hh
      exact (mul_lt_mul_of_pos_left (tick_strict h) hq).not_ge hh
  constructor
  · linarith only [cumulative_increment G hxy, he i, he j]
  · linarith only [cumulative_increment G (hb i).1, cumulative_increment G (hb j).2,
      cumulative_zero G, he i, he j, hvol]

/-- Pull a set of Haar mass at least `q` back to one full turn. -/
lemma lifted_mass {A : Set UnitAddCircle} (hA : MeasurableSet A)
    (hvol : q ≤ haarAddCircle.real A) :
    q ≤ cumulative (((↑) : ℝ → UnitAddCircle) ⁻¹' A) 1 := by
  have hμ : (volume : Measure UnitAddCircle) = haarAddCircle := by
    rw [volume_eq_smul_haarAddCircle]
    simp
  rw [← hμ, Measure.real, add_projection_respects_measure 1 0 hA, zero_add] at hvol
  exact hvol

end HyperbolicCross.Large
