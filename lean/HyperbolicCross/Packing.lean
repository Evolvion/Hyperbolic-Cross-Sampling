import HyperbolicCross.Shapes
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Packing dense tiles by a second moment on the missing set

Only intersections inside E are counted. The row estimate interpolates the
mass of one tile in E with the geometric overlap estimate at each shape.
The interpolation exponent can be any number in (0,1]. In particular,
an exponent of 1/8 gives powers 9/8 and 5/4 in the final counting bound.
-/

open Finset MeasureTheory
noncomputable section
namespace HyperbolicCross
namespace Packing

variable {d : ℕ} {ρ q α A l v : ℝ}

/-- The sum of the level differences in all coordinates. -/
def gap (a b : Fin d → ℕ) := ∑ k, levelGap (a k) (b k)

/-- Full geometric row bound with no dependence on the range of levels. -/
def envelope (d : ℕ) (ρ : ℝ) := ((1+ρ)/(1-ρ))^d

theorem envelope_pos (d : ℕ) (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    0 < envelope d ρ := by
  have ht := sub_pos.mpr hr
  unfold envelope
  positivity

theorem geometric_interval (hρ : 0 ≤ ρ) (hr : ρ < 1) (i n : ℕ) :
    (∑ j ∈ range (i+1+n), ρ ^ levelGap i j) ≤ (1+ρ)/(1-ρ) := by
  have left : (∑ j ∈ range (i+1), ρ ^ levelGap i j) =
      ρ * (∑ j ∈ range i, ρ^j) + 1 := by
    rw [← geom_sum_succ, ← sum_range_reflect (fun j ↦ ρ^j) (i+1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    congr 1
    unfold levelGap
    omega
  have right : (∑ j ∈ range n, ρ ^ levelGap i (i+1+j)) =
      ρ * (∑ j ∈ range n, ρ^j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← pow_succ']
    congr 1
    unfold levelGap
    omega
  rw [sum_range_add, left, right, le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [congrArg (fun x ↦ ρ * x) (geom_sum_mul ρ i),
    congrArg (fun x ↦ ρ * x) (geom_sum_mul ρ n),
    mul_nonneg hρ (pow_nonneg hρ i), mul_nonneg hρ (pow_nonneg hρ n)]

/-- Enlarge the shape set to a box and factor the geometric sum coordinatewise. -/
theorem geometric_shapes (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (a : Fin d → ℕ) (S : Finset (Fin d → ℕ)) :
    (∑ b ∈ S, ρ ^ gap a b) ≤ envelope d ρ := by
  let t (k : Fin d) := range (a k + 1 + S.sup (fun b ↦ b k))
  let f (k : Fin d) (j : ℕ) := ρ ^ levelGap (a k) j
  have hsub : S ⊆ Fintype.piFinset t := by
    intro b hb
    refine Fintype.mem_piFinset.mpr fun k ↦ mem_range.mpr ?_
    have h : b k ≤ S.sup (fun u ↦ u k) := le_sup (f := fun u ↦ u k) hb
    omega
  calc
    _ ≤ ∑ b ∈ Fintype.piFinset t, ρ ^ gap a b :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ pow_nonneg hρ _)
    _ = ∏ k, ∑ j ∈ t k, f k j := by
      rw [prod_univ_sum t f]
      exact sum_congr rfl fun b _ ↦ (prod_pow_eq_pow_sum univ
        (fun k ↦ levelGap (a k) (b k)) ρ).symm
    _ ≤ ∏ _ : Fin d, (1+ρ)/(1-ρ) := prod_le_prod₀
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ pow_nonneg hρ _)
      (fun k _ ↦ geometric_interval hρ hr (a k) _)
    _ = _ := by simp [envelope, div_pow]


/-- Interpolate the two bounds without dividing by the mass of a tile. -/
theorem interpolate {x w z : ℝ} (hw : 0 ≤ w) (hz : 0 < z)
    (hα : 0 < α) (hα' : α ≤ 1) (hx : x ≤ w) (hx' : x ≤ w*z) :
    x ≤ w * z^α := by
  by_cases h : 1 ≤ z
  · exact hx.trans (le_mul_of_one_le_right hw (Real.one_le_rpow h hα.le))
  · have he := Real.rpow_le_rpow_of_exponent_ge hz (le_of_not_ge h) hα'
    rw [Real.rpow_one] at he
    exact hx'.trans (mul_le_mul_of_nonneg_left he hw)

theorem interpolate_shape {x w : ℝ} (hA : 0 < A) (hl : 0 < l) (hv : 0 < v)
    (hq : 0 < q) (hα : 0 < α) (hα' : α ≤ 1) (n : ℕ) (hw : l*v ≤ w)
    (hx : x ≤ w) (hx' : x ≤ A/l * (v * q^n)) :
    x ≤ w * (A/l^2)^α * (q^α)^n := by
  have hw0 := (mul_pos hl hv).le.trans hw
  have hz : 0 < A/l^2 * q^n := by positivity
  have hb : x ≤ w * (A/l^2 * q^n) := by
    refine hx'.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw hz.le))
    field_simp
  have he := interpolate hw0 hz hα hα' hx hb
  rw [Real.mul_rpow (by positivity) (pow_nonneg hq.le n), ← Real.rpow_natCast_mul hq.le,
    mul_comm (n:ℝ) α, Real.rpow_mul_natCast hq.le, ← mul_assoc] at he
  exact he

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {s : Finset ι} {R : ι → Set Ω} {a : ι → Fin d → ℕ} {E : Set Ω}

/-- Tiles in a fixed shape need only be disjoint almost everywhere. -/
def separated (μ : Measure Ω) (s : Finset ι) (R : ι → Set Ω) (a : ι → Fin d → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = a j → AEDisjoint μ (R i) (R j)

/-- Disjointness gives a bound for one shape on every measurable test set F. -/
theorem shape_mass [IsFiniteMeasure μ] {F : Set Ω} (hF : MeasurableSet F)
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hsep : separated μ s R a)
    (u : Fin d → ℕ) :
    ∑ j ∈ s with a j = u, μ.real (F ∩ R j) ≤ μ.real F := by
  let t := s.filter (fun i ↦ a i = u)
  have hd : (t : Set ι).Pairwise
      (Function.onFun (AEDisjoint μ) (fun i ↦ F ∩ R i)) := by
    intro i hi j hj hne
    obtain ⟨his, hie⟩ := mem_filter.mp (show i ∈ t from hi)
    obtain ⟨hjs, hje⟩ := mem_filter.mp (show j ∈ t from hj)
    exact (hsep i his j hjs hne (hie.trans hje.symm)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hm : ∀ i ∈ t, NullMeasurableSet (F ∩ R i) μ :=
    fun i hi ↦ (hF.inter (hR i (mem_filter.mp hi).1)).nullMeasurableSet
  rw [← measureReal_biUnion_finset₀ hd hm]
  exact measureReal_mono (Set.iUnion_subset fun _ ↦
    Set.iUnion_subset fun _ ↦ Set.inter_subset_left)

/-- Every selected tile contributes at least l v on E. -/
theorem lower_mass (hdense : ∀ i ∈ s, l*v ≤ μ.real (E ∩ R i)) :
    (s.card:ℝ) * (l*v) ≤ ∑ i ∈ s, μ.real (E ∩ R i) := by
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := s) (f := fun _ ↦ l*v) (g := fun i ↦ μ.real (E ∩ R i)) hdense)

/-- In particular, at most A/l selected tiles have the same shape. -/
theorem shape_count [IsFiniteMeasure μ]
    (hE : MeasurableSet E) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hsep : separated μ s R a) (hl : 0 < l) (hv : 0 < v) (hsize : μ.real E ≤ A*v)
    (hdense : ∀ i ∈ s, l*v ≤ μ.real (E ∩ R i)) (u : Fin d → ℕ) :
    ((s.filter (fun i ↦ a i = u)).card : ℝ) ≤ A/l := by
  rw [le_div_iff₀ hl]
  apply le_of_mul_le_mul_right _ hv
  rw [mul_assoc]
  exact (lower_mass (fun i hi ↦ hdense i (mem_filter.mp hi).1)).trans
    ((shape_mass hE hR hsep u).trans hsize)


/-- For one tile and one shape use both the restricted mass and the unrestricted
pairwise overlap. -/
theorem one_shape [IsFiniteMeasure μ]
    (hE : MeasurableSet E) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hsep : separated μ s R a)
    (hA : 0 < A) (hl : 0 < l) (hv : 0 < v) (hq : 0 < q)
    (hα : 0 < α) (hα' : α ≤ 1) (hsize : μ.real E ≤ A*v)
    (hdense : ∀ i ∈ s, l*v ≤ μ.real (E ∩ R i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, μ.real (R i ∩ R j) ≤ v * q ^ gap (a i) (a j))
    {i : ι} (hi : i ∈ s) (u : Fin d → ℕ) :
    (∑ j ∈ s with a j = u, μ.real (E ∩ R i ∩ R j)) ≤
      μ.real (E ∩ R i) * (A/l^2)^α * (q^α) ^ gap (a i) u := by
  refine interpolate_shape hA hl hv hq hα hα' _ (hdense i hi)
    (shape_mass (hE.inter (hR i hi)) hR hsep u) ?_
  calc
    _ ≤ ∑ _j ∈ s.filter (fun j ↦ a j = u), v * q ^ gap (a i) u := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨hjs, hju⟩ := mem_filter.mp hj
      rw [← hju]
      rw [Set.inter_assoc]
      exact le_trans (measureReal_mono Set.inter_subset_right) (hpair i hi j hjs)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (shape_count hE hR hsep hl hv hsize hdense u)
        (by positivity)

/-- The geometric estimate sums over all shapes, with no bound on the levels. -/
theorem restricted_row [IsFiniteMeasure μ]
    (hE : MeasurableSet E) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hsep : separated μ s R a)
    (hA : 0 < A) (hl : 0 < l) (hv : 0 < v) (hq : 0 < q) (hq' : q < 1)
    (hα : 0 < α) (hα' : α ≤ 1) (hsize : μ.real E ≤ A*v)
    (hdense : ∀ i ∈ s, l*v ≤ μ.real (E ∩ R i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, μ.real (R i ∩ R j) ≤ v * q ^ gap (a i) (a j))
    {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, μ.real (E ∩ R i ∩ R j)) ≤
      envelope d (q^α) * (A/l^2)^α * μ.real (E ∩ R i) := by
  have hm : ∀ j ∈ s, a j ∈ s.image a := fun j hj ↦ mem_image_of_mem a hj
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ u ∈ s.image a, μ.real (E ∩ R i) * (A/l^2)^α * (q^α) ^ gap (a i) u :=
      sum_le_sum fun u _ ↦ one_shape hE hR hsep hA hl hv hq hα hα' hsize hdense hpair hi u
    _ ≤ μ.real (E ∩ R i) * (A/l^2)^α * envelope d (q^α) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric_shapes (by positivity)
        (Real.rpow_lt_one hq.le hq' hα) (a i) _) (mul_nonneg measureReal_nonneg (by positivity))
    _ = _ := by ring


/-! ## First and second moments on E -/

/-- Multiplicity of the selected tiles at one point. -/
def visits (s : Finset ι) (R : ι → Set Ω) (x : Ω) : ℝ :=
  ∑ i ∈ s, (R i).indicator (1 : Ω → ℝ) x

omit [MeasurableSpace Ω] in
theorem visits_sq (s : Finset ι) (R : ι → Set Ω) (x : Ω) :
    (visits s R x)^2 =
      ∑ i ∈ s, ∑ j ∈ s, (R i ∩ R j).indicator (1 : Ω → ℝ) x := by
  rw [visits, sq, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hi : x ∈ R i <;> by_cases hj : x ∈ R j <;> simp [hi, hj]

theorem one_visit {F : Set Ω} (hF : MeasurableSet F) :
    (∫ x in E, F.indicator (1 : Ω → ℝ) x ∂μ) = μ.real (E ∩ F) := by
  rw [integral_indicator_one hF, Measure.real, Measure.restrict_apply hF, Set.inter_comm]
  rfl

theorem first_moment [IsFiniteMeasure μ] (hR : ∀ i ∈ s, MeasurableSet (R i)) :
    (∫ x in E, visits s R x ∂μ) = ∑ i ∈ s, μ.real (E ∩ R i) := by
  unfold visits
  have hi : ∀ i ∈ s, Integrable ((R i).indicator (1 : Ω → ℝ)) (μ.restrict E) :=
    fun i hi ↦ (integrable_const (1:ℝ)).indicator (hR i hi)
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i hi ↦ one_visit (hR i hi)

theorem second_moment [IsFiniteMeasure μ] (hR : ∀ i ∈ s, MeasurableSet (R i)) :
    (∫ x in E, (visits s R x)^2 ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, μ.real (E ∩ R i ∩ R j) := by
  simp_rw [visits_sq]
  have hi : ∀ i ∈ s, ∀ j ∈ s, Integrable
      ((R i ∩ R j).indicator (1 : Ω → ℝ)) (μ.restrict E) :=
    fun i hi j hj ↦ (integrable_const (1:ℝ)).indicator ((hR i hi).inter (hR j hj))
  rw [integral_finsetSum _ (fun i h ↦ integrable_finsetSum _ (hi i h))]
  refine sum_congr rfl fun i h ↦ ?_
  rw [integral_finsetSum _ (hi i h)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [one_visit ((hR i h).inter (hR j hj)), Set.inter_assoc]

/-- Retaining E in both moments is what improves the powers of A and l. -/
theorem restricted_moment [IsFiniteMeasure μ]
    (hE : MeasurableSet E) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hsep : separated μ s R a)
    (hA : 0 < A) (hl : 0 < l) (hv : 0 < v) (hq : 0 < q) (hq' : q < 1)
    (hα : 0 < α) (hα' : α ≤ 1) (hsize : μ.real E ≤ A*v)
    (hdense : ∀ i ∈ s, l*v ≤ μ.real (E ∩ R i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, μ.real (R i ∩ R j) ≤ v * q ^ gap (a i) (a j)) :
    (∫ x in E, (visits s R x)^2 ∂μ) ≤
      envelope d (q^α) * (A/l^2)^α * (∫ x in E, visits s R x ∂μ) := by
  rw [second_moment hR, first_moment hR, mul_sum]
  exact sum_le_sum fun _ hi ↦
    restricted_row hE hR hsep hA hl hv hq hq' hα hα' hsize hdense hpair hi


/-- The needed Cauchy–Schwarz consequence follows by integrating (f−B)² ≥ 0.
This formulation does not divide by the first moment or by the mass of E. -/
theorem first_from_second [IsFiniteMeasure μ] {f : Ω → ℝ} {B : ℝ}
    (hB : 0 < B) (hf : IntegrableOn f E μ)
    (hf2 : IntegrableOn (fun x ↦ (f x)^2) E μ)
    (h : (∫ x in E, (f x)^2 ∂μ) ≤ B * (∫ x in E, f x ∂μ)) :
    (∫ x in E, f x ∂μ) ≤ B * μ.real E := by
  have hh : (∫ x in E, (2*B) * f x - B^2 ∂μ) ≤ B * (∫ x in E, f x ∂μ) := by
    refine le_trans (integral_mono ((hf.const_mul _).sub (integrable_const _)) hf2 ?_) h
    intro x
    change 2*B * f x - B^2 ≤ (f x)^2
    linarith [sq_nonneg (f x - B)]
  rw [integral_sub (hf.const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const, smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hB
  linarith

theorem visits_first [IsFiniteMeasure μ] {B : ℝ}
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hB : 0 < B)
    (h : (∫ x in E, (visits s R x)^2 ∂μ) ≤ B * (∫ x in E, visits s R x ∂μ)) :
    (∫ x in E, visits s R x ∂μ) ≤ B * μ.real E := by
  refine first_from_second hB ?_ ?_ h
  · exact integrable_finsetSum s fun i hi ↦
      (integrable_const (1:ℝ)).indicator (hR i hi)
  · simp_rw [visits_sq]
    exact integrable_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦
      (integrable_const (1:ℝ)).indicator ((hR i hi).inter (hR j hj))

/-- Simplify the two powers from interpolation and the first moment. -/
theorem normalize_count {B X : ℝ} (hA : 0 < A) (hl : 0 < l) (hv : 0 < v)
    (h : X * (l*v) ≤ B * (A/l^2)^α * (A*v)) :
    X ≤ B * A^(1+α) / l^(1+2*α) := by
  rw [Real.rpow_add hA, Real.rpow_add hl, Real.rpow_one, Real.rpow_one,
    Real.rpow_mul hl.le, Real.rpow_two]
  rw [Real.div_rpow hA.le (by positivity)] at h
  apply le_of_mul_le_mul_right _ (mul_pos hl hv)
  refine h.trans (le_of_eq ?_)
  field_simp


/-- Dense tile count for arbitrary geometric decay and interpolation exponent.
The tile parameter v serves as a reference volume. Only the overlap and
density hypotheses use it, so no regularity of tile boundaries is required. -/
theorem dense_count [IsFiniteMeasure μ]
    (hE : MeasurableSet E) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hsep : separated μ s R a)
    (hA : 0 < A) (hl : 0 < l) (hv : 0 < v) (hq : 0 < q) (hq' : q < 1)
    (hα : 0 < α) (hα' : α ≤ 1) (hsize : μ.real E ≤ A*v)
    (hdense : ∀ i ∈ s, l*v ≤ μ.real (E ∩ R i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, μ.real (R i ∩ R j) ≤ v * q ^ gap (a i) (a j)) :
    (s.card:ℝ) ≤ envelope d (q^α) * A^(1+α) / l^(1+2*α) := by
  have hc : 0 < envelope d (q^α) :=
    envelope_pos d (by positivity) (Real.rpow_lt_one hq.le hq' hα)
  have hb : 0 < envelope d (q^α) * (A/l^2)^α := by positivity
  have hm := restricted_moment hE hR hsep hA hl hv hq hq' hα hα' hsize hdense hpair
  apply normalize_count hA hl hv
  calc
    _ ≤ ∫ x in E, visits s R x ∂μ := by rw [first_moment hR]; exact lower_mass hdense
    _ ≤ envelope d (q^α) * (A/l^2)^α * μ.real E := visits_first hR hb hm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize hb.le

/-- Dimension constant for dyadic equal-volume rectangles. -/
def dyadicConstant (d : ℕ) :=
  envelope d ((1 / Real.sqrt 2) ^ (1/8:ℝ))

theorem dyadic_ratio_lt_one : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_iff₀ (by positivity), one_mul, Real.lt_sqrt (by norm_num)]
  norm_num

theorem dyadicConstant_pos (d : ℕ) : 0 < dyadicConstant d :=
  envelope_pos d (by positivity) (Real.rpow_lt_one (by positivity) dyadic_ratio_lt_one
    (by norm_num))

/-- The dyadic packing estimate used for the dense tiles. The hypotheses permit
every positive A and l, in particular A ≥ 1 and 0 < l ≤ 1. -/
theorem dyadic_count [IsFiniteMeasure μ]
    (hE : MeasurableSet E) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hsep : separated μ s R a)
    (hA : 0 < A) (hl : 0 < l) (hv : 0 < v) (hsize : μ.real E ≤ A*v)
    (hdense : ∀ i ∈ s, l*v ≤ μ.real (E ∩ R i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, μ.real (R i ∩ R j) ≤
      v * (1 / Real.sqrt 2) ^ gap (a i) (a j)) :
    (s.card:ℝ) ≤ dyadicConstant d * A^(9/8:ℝ) / l^(5/4:ℝ) := by
  have hc := dense_count hE hR hsep hA hl hv (by positivity) dyadic_ratio_lt_one
    (by norm_num : (0:ℝ) < 1/8) (by norm_num) hsize hdense hpair
  rw [show (1:ℝ) + 1/8 = 9/8 by norm_num,
    show (1:ℝ) + 2 * (1/8) = 5/4 by norm_num] at hc
  exact hc


/-- The coordinatewise intersection bound for equal-level-sum rectangles
has exactly the geometric factor used above. -/
theorem dyadic_overlap {n : ℕ} {u b : Fin d → ℕ} (hu : ∑ k, u k = n)
    (hb : ∑ k, b k = n) :
    ((2:ℝ) ^ (∑ k, max (u k) (b k)))⁻¹ =
      ((2:ℝ)^n)⁻¹ * (1 / Real.sqrt 2) ^ gap u b := by
  have he : 2 * (∑ k, max (u k) (b k)) = 2*n + gap u b := by
    calc
      _ = ∑ k, (u k + b k + levelGap (u k) (b k)) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        unfold levelGap
        omega
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, hu, hb, two_mul, gap]
  have hp := congrArg (fun m : ℕ ↦ (Real.sqrt 2)^m) he
  change (Real.sqrt 2) ^ (2 * (∑ k, max (u k) (b k))) =
    (Real.sqrt 2) ^ (2*n + gap u b) at hp
  rw [pow_add, pow_mul, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hp
  rw [hp, mul_inv, one_div, inv_pow]

/-- Equal-volume rectangles stated using the product of shorter side lengths. -/
theorem rectangle_count [IsFiniteMeasure μ] {n : ℕ}
    (hE : MeasurableSet E) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hsep : separated μ s R a) (hsum : ∀ i ∈ s, ∑ k, a i k = n)
    (hA : 0 < A) (hl : 0 < l) (hsize : μ.real E ≤ A * ((2:ℝ)^n)⁻¹)
    (hdense : ∀ i ∈ s, l * ((2:ℝ)^n)⁻¹ ≤ μ.real (E ∩ R i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, μ.real (R i ∩ R j) ≤
      ∏ k, ((2:ℝ) ^ max (a i k) (a j k))⁻¹) :
    (s.card:ℝ) ≤ dyadicConstant d * A^(9/8:ℝ) / l^(5/4:ℝ) := by
  refine dyadic_count hE hR hsep hA hl (by positivity) hsize hdense ?_
  intro i hi j hj
  rw [← dyadic_overlap (hsum i hi) (hsum j hj)]
  simpa only [prod_inv_distrib, prod_pow_eq_pow_sum] using hpair i hi j hj

end Packing
end HyperbolicCross

