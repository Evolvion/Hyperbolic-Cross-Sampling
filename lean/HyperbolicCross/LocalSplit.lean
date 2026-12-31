import HyperbolicCross.KernelNorm
import HyperbolicCross.LocalDefs
import HyperbolicCross.VolumeUpperDefs
import Mathlib.MeasureTheory.Measure.Haar.Unique


/-!
# Coarse splitting at an arbitrary stride

Every coarse tensor is bounded by an averaging weight at stride four, with
loss at most one stride and four dyadic levels per coordinate. Summation
gives a high moment on the missing part. The elementary power inequality
then combines that moment with the mass of the kernel on the same set.
-/

open MeasureTheory Finset
noncomputable section
namespace HyperbolicCross.Kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d h N s p : ℕ} {b C U : ℝ}
omit [Fintype ι] in
/-- Retain as much total level as possible under a fixed budget. -/
theorem truncate_levels (T : Finset ι) (m : ι → ℕ) (n : ℕ) :
    ∃ a : ι → ℕ, (∀ i, a i ≤ m i) ∧ (∑ i ∈ T, a i) = min n (∑ i ∈ T, m i) := by
  induction T using Finset.induction_on generalizing n with
  | empty => exact ⟨m, fun _ ↦ le_rfl, by simp⟩
  | @insert i T hi ih =>
    let t := min n (m i)
    obtain ⟨a, ha, he⟩ := ih (n-t)
    refine ⟨Function.update a i t, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · rw [hk, Function.update_self]
        exact min_le_right _ _
      · rw [Function.update_of_ne hk]
        exact ha k
    · rw [sum_insert hi, Function.update_self, sum_update_of_notMem hi, he, sum_insert hi]
      unfold t
      omega

theorem coarse_shape (hd : 1 ≤ d) {j : Fin d → ℕ}
    (hj : j ∈ simplex (Fin d) (depth d N s)) :
    ∃ a ∈ simplex (Fin d) (depth d N 4), (∀ i, 4*a i ≤ s*(j i-1)) ∧
      s*(∑ i, j i) ≤ 4*(∑ i, a i) + d*s + 4*d := by
  let m (i : Fin d) := s*(j i-1)/4
  obtain ⟨a, ha, he⟩ := truncate_levels univ m (depth d N 4)
  refine ⟨a, mem_simplex.mpr (he.trans_le (min_le_left _ _)), ?_, ?_⟩
  · intro i
    exact (Nat.mul_le_mul_left _ (ha i)).trans (Nat.mul_div_le _ _)
  · rw [he]
    rcases le_total (∑ i, m i) (depth d N 4) with hm | hm
    · rw [min_eq_right hm]
      have h (i : Fin d) : s*j i ≤ 4*m i + s + 4 := by
        unfold m
        rw [Nat.mul_sub_one]
        omega
      have hh := sum_le_sum (s := univ) (fun i _ ↦ h i)
      simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_comm d 4] using hh
    · rw [min_eq_left hm]
      have hsum := Nat.mul_le_mul_left s (mem_simplex.mp hj)
      rw [depth, Nat.mul_add, Nat.mul_comm s d] at hsum
      rw [depth]
      have hdiv := Nat.mul_div_le (Nat.log 2 N) s
      omega

def tensorCost (d : ℕ) : ℝ := 88^d * 2^(4*d)

theorem tensorCost_pos (d : ℕ) : 0 < tensorCost d := by
  unfold tensorCost
  positivity

/-- One and the same shape works at every centre. -/
theorem tensor_bump (hd : 1 ≤ d) (w : Bool) {j : Fin d → ℕ}
    (hj : j ∈ simplex (Fin d) (depth d N s)) :
    ∃ a ∈ simplex (Fin d) (depth d N 4), ∀ x y,
      ‖tensor w s j (x-y)‖ ≤ tensorCost d * 2^(d*s) * (scale a * bump a x y) := by
  obtain ⟨a, ha, hcoord, hsum⟩ := coarse_shape hd hj
  refine ⟨a, ha, fun x y ↦ ?_⟩
  rw [tensor, norm_prod]
  calc
    _ ≤ ∏ i, (88 * 2^(s*j i)) * peak (4*a i) ((x-y) i) := by
      refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ?_)
      refine (layer_bound w s (j i) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (pow_le_of_le_one (peak_nonneg _ _) (peak_le_one _ _) (by decide : 4 ≠ 0)).trans
        (peak_anti _ (hcoord i))
    _ = 88^d * 2^(s*(∑ i, j i)) * bump a x y := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_pow_eq_pow_sum, ← mul_sum]
      rfl
    _ ≤ 88^d * 2^(4*(∑ i, a i) + d*s + 4*d) * bump a x y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hsum) (by positivity)) (bump_nonneg _ _ _)
    _ = _ := by
      rw [pow_add, pow_add, tensorCost, scale]
      ring


variable {f : (Fin d → UnitAddCircle) → ℂ}

/-- For each tensor use its own averaging shape, then the common local bound. -/
theorem tensor_moment (hd : 1 ≤ d) (hp : 1 ≤ p) (w : Bool)
    {j : Fin d → ℕ} (hj : j ∈ simplex (Fin d) (depth d N s))
    (hf : Continuous f)
    (hu : ∀ a ∈ simplex (Fin d) (depth d N 4), ∀ z, localNorm p a z f ≤ U)
    (x : Fin d → UnitAddCircle) :
    (∫ y, ‖tensor w s j (x-y)‖ * ‖f y‖^p ∂torusMeasure (Fin d)) ≤
      tensorCost d * 2^(d*s) * U^p := by
  obtain ⟨a, ha, he⟩ := tensor_bump hd w hj
  let L := tensorCost d * 2^(d*s)
  have hleft : Continuous (fun y ↦ ‖tensor w s j (x-y)‖ * ‖f y‖^p) :=
    (((tensor_continuous w s j).comp (continuous_const.sub continuous_id)).norm.mul
      (hf.norm.pow p))
  have hright : Continuous (fun y ↦ L * (scale a * (bump a x y * ‖f y‖^p))) :=
    continuous_const.mul (continuous_const.mul ((bump_continuous _ _).mul (hf.norm.pow p)))
  calc
    _ ≤ (∫ y, L * (scale a * (bump a x y * ‖f y‖^p)) ∂torusMeasure (Fin d)) := by
      refine integral_mono (hleft.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hright.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun y ↦ ?_)
      exact (mul_le_mul_of_nonneg_right (he x y) (by positivity : 0 ≤ ‖f y‖^p)).trans_eq
        (by unfold L; ring)
    _ = L * localNorm p a x f ^ p := by
      rw [integral_const_mul, integral_const_mul, localNorm_weighted hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (localNorm_nonneg p a x f) (hu a ha x) p)
      (mul_nonneg (tensorCost_pos d).le (by positivity))

/-- The factor polynomial in the depth occurs inside the p-th moment. -/
theorem poly_moment (hd : 1 ≤ d) (hp : 1 ≤ p) (w : Bool)
    (hf : Continuous f) (hU : 0 ≤ U)
    (hu : ∀ a ∈ simplex (Fin d) (depth d N 4), ∀ z, localNorm p a z f ≤ U)
    (x : Fin d → UnitAddCircle) (s : ℕ) :
    (∫ y, ‖poly w s (simplex (Fin d) (depth d N s)) (x-y)‖ * ‖f y‖^p
      ∂torusMeasure (Fin d)) ≤
      ((depth d N s:ℝ)+1)^d * (tensorCost d * 2^(d*s) * U^p) := by
  let S := simplex (Fin d) (depth d N s)
  let v (j : Fin d → ℕ) (y : Fin d → UnitAddCircle) :=
    ‖tensor w s j (x-y)‖ * ‖f y‖^p
  have hi : ∀ j ∈ S, Integrable (v j) (torusMeasure (Fin d)) := by
    intro j _
    have hc : Continuous (v j) :=
      (((tensor_continuous w s j).comp (continuous_const.sub continuous_id)).norm.mul
        (hf.norm.pow p))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Continuous (fun y ↦ ‖poly w s S (x-y)‖ * ‖f y‖^p) :=
    (((poly_continuous w s S).comp (continuous_const.sub continuous_id)).norm.mul (hf.norm.pow p))
  calc
    _ ≤ ∫ y, ∑ j ∈ S, v j y ∂torusMeasure (Fin d) := by
      refine integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_finsetSum _ hi) (fun y ↦ ?_)
      unfold v poly
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ _j ∈ S, tensorCost d * 2^(d*s) * U^p := by
      rw [integral_finsetSum _ hi]
      exact sum_le_sum fun _ hj ↦ tensor_moment hd hp w hj hf hu x
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : S.card ≤ (depth d N s + 1)^d := by
        simpa only [Fintype.card_fin] using simplex_card (ι := Fin d) (depth d N s)
      have ht := tensorCost_pos d
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)


/-! ## Moving the depth factor inside the target norm -/

def momentCost (d : ℕ) := ((d:ℝ)+1)^d * tensorCost d

theorem momentCost_pos (d : ℕ) : 0 < momentCost d :=
  mul_pos (by positivity) (tensorCost_pos _)

def coarseConstant (h : ℕ) : ℝ := 22528^(h+1) + momentCost (h+1)

theorem one_le_coarseConstant (h : ℕ) : 1 ≤ coarseConstant h :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 22528)).trans
    (le_add_of_nonneg_right (momentCost_pos _).le)

theorem depth_height (d N s : ℕ) :
    (depth d N s : ℝ)+1 ≤ ((d:ℝ)+1) * Volume.height N := by
  have hh : ((Nat.log 2 N / s : ℕ):ℝ) ≤ (Nat.log 2 N:ℝ) := by
    exact_mod_cast Nat.div_le_self (Nat.log 2 N) s
  rw [depth, Nat.cast_add, Volume.height]
  linarith only [hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]

/-- At p=64d the admissible loss raised to the p-th power equals H^(2h),
which absorbs the full d-dimensional count for h ≥ 1 and d=h+1. -/
theorem height_power (hh : 1 ≤ h) (N : ℕ) :
    Volume.height N ^ (h+1) ≤
      (Volume.height N ^ ((h:ℝ)/(32*((h:ℝ)+1)))) ^ (64*(h+1)) := by
  have hH : 1 ≤ Volume.height N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he : (h:ℝ)/(32*((h:ℝ)+1)) * ((64*(h+1):ℕ):ℝ) = ((2*h:ℕ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [← Real.rpow_mul_natCast (one_pos.le.trans hH), he, Real.rpow_natCast]
  exact pow_le_pow_right₀ hH (by omega)

theorem coarse_moment {f : (Fin (h+1) → UnitAddCircle) → ℂ}
    (hh : 1 ≤ h) (hf : Continuous f) (hU : 0 ≤ U)
    (hu : ∀ a ∈ simplex (Fin (h+1)) (depth (h+1) N 4),
      ∀ z, localNorm (64*(h+1)) a z f ≤ U)
    (x : Fin (h+1) → UnitAddCircle) (s : ℕ) :
    (∫ y, ‖poly true s (simplex (Fin (h+1)) (depth (h+1) N s)) (x-y)‖ *
      ‖f y‖^(64*(h+1)) ∂torusMeasure (Fin (h+1))) ≤
      momentCost (h+1) * 2^((h+1)*s) *
        (Volume.height N ^ ((h:ℝ)/(32*((h:ℝ)+1))) * U) ^ (64*(h+1)) := by
  have hcnt := (pow_le_pow_left₀ (by positivity) (depth_height (h+1) N s) (h+1))
  rw [mul_pow] at hcnt
  have hcnt' := hcnt.trans (mul_le_mul_of_nonneg_left (height_power hh N) (by positivity))
  have ht := tensorCost_pos (h+1)
  exact (poly_moment (by omega : 1 ≤ h+1) (by omega : 1 ≤ 64*(h+1)) true hf hU hu x s).trans
    ((mul_le_mul_of_nonneg_right hcnt' (by positivity)).trans_eq (by
      rw [momentCost, mul_pow]
      ring))


/-! ## Splitting the weighted first moment -/

/-- The threshold t separates values below and above it. -/
theorem power_split {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hp : 1 ≤ p) :
    t^(p-1) * r ≤ t^p + r^p := by
  rcases le_total r t with h | h
  · refine (mul_le_mul_of_nonneg_left h (pow_nonneg ht (p-1))).trans ?_
    rw [← pow_succ, Nat.sub_add_cancel hp]
    exact le_add_of_nonneg_right (pow_nonneg hr _)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h (p-1)) hr).trans ?_
    rw [← pow_succ, Nat.sub_add_cancel hp]
    exact le_add_of_nonneg_left (pow_nonneg ht _)

/-- A bound for the weighted mass on E and a global p-th moment suffice.
Using every threshold t>T includes T=0 without dividing by the norm. -/
theorem weighted_missing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} {w v : Ω → ℝ} {B D T : ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hD : 0 < D) (hT : 0 ≤ T)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hi : Integrable w μ) (hi₁ : Integrable (fun x ↦ w x * v x) μ)
    (hiₚ : Integrable (fun x ↦ w x * (v x)^p) μ)
    (hmass : (∫ x in E, w x ∂μ) ≤ B)
    (hmoment : (∫ x, w x * (v x)^p ∂μ) ≤ D * T^p) :
    (∫ x in E, w x * v x ∂μ) ≤ (B+D)*T := by
  have hd := add_pos_of_nonneg_of_pos hB hD
  apply (div_le_iff₀' hd).mp
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ (div_le_iff₀' hd).mpr ?_
  have ht0 := hT.trans_lt ht
  have hn : ∀ x, 0 ≤ w x * (v x)^p := fun x ↦ mul_nonneg (hw x) (pow_nonneg (hv x) _)
  apply le_of_mul_le_mul_left _ (pow_pos ht0 (p-1))
  calc
    _ = ∫ x in E, t^(p-1) * (w x * v x) ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x in E, t^p * w x + w x * (v x)^p ∂μ := by
      refine integral_mono (hi₁.const_mul _).integrableOn
        ((hi.const_mul _).add hiₚ).integrableOn fun x ↦ ?_
      have he := mul_le_mul_of_nonneg_left (power_split ht0.le (hv x) hp) (hw x)
      rw [mul_add] at he
      change t^(p-1) * (w x * v x) ≤ t^p * w x + w x * (v x)^p
      linarith only [he]
    _ ≤ t^p * B + D * t^p := by
      rw [integral_add (hi.const_mul _).integrableOn hiₚ.integrableOn, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hmass (pow_nonneg ht0.le _))
        ((setIntegral_le_integral hiₚ (Filter.Eventually.of_forall hn)).trans
          (hmoment.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT ht.le _) hD.le)))
    _ = _ := by
      have he : t^(p-1) * t = t^p := by rw [← pow_succ, Nat.sub_add_cancel hp]
      rw [mul_left_comm (t^(p-1)), he]
      ring


/-- The good part of a translated reproducer costs only its integral norm. -/
theorem convolution_split {K : (Fin d → UnitAddCircle) → ℂ}
    {E : Set (Fin d → UnitAddCircle)} {L : ℝ} (hE : MeasurableSet E)
    (hobs : ∀ᵐ y ∂torusMeasure (Fin d), y ∉ E → ‖f y‖ ≤ 1)
    (hf : Continuous f) (hK : Continuous K)
    (hL : (∫ y, ‖K y‖ ∂torusMeasure (Fin d)) ≤ L)
    (x : Fin d → UnitAddCircle) (hrepro : (∫ y, K (x-y) * f y ∂torusMeasure (Fin d)) = f x) :
    ‖f x‖ ≤ L + (∫ y in E, ‖K (x-y)‖ * ‖f y‖ ∂torusMeasure (Fin d)) := by
  let μ := torusMeasure (Fin d)
  let w := fun y ↦ ‖K (x-y)‖
  have hw : Continuous w := (hK.comp (continuous_const.sub continuous_id)).norm
  have hi : Integrable w μ := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : Integrable (fun y ↦ w y * ‖f y‖) μ :=
    (hw.mul hf.norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgood : (∫ y in Eᶜ, w y * ‖f y‖ ∂μ) ≤ L := by
    refine le_trans (setIntegral_mono_ae_restrict hi'.integrableOn hi.integrableOn ?_) ?_
    · refine (ae_restrict_iff' hE.compl).mpr ?_
      filter_upwards [hobs] with y hy hyE
      exact mul_le_of_le_one_right (norm_nonneg _) (hy hyE)
    · refine (setIntegral_le_integral hi (Filter.Eventually.of_forall
        fun _ ↦ norm_nonneg _)).trans ?_
      have hn : μ.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular μ
      unfold w
      rw [integral_sub_left_eq_self (fun y ↦ ‖K y‖) μ x]
      exact hL
  have htotal : ‖f x‖ ≤ ∫ y, w y * ‖f y‖ ∂μ := by
    rw [← hrepro]
    simpa only [norm_mul] using norm_integral_le_integral_norm (μ := μ) (fun y ↦ K (x-y) * f y)
  rw [← integral_add_compl hE hi', add_comm] at htotal
  exact htotal.trans (add_le_add_left hgood _)

theorem coarse_missing_mass {E : Set (Fin d → UnitAddCircle)}
    (hN : 1 ≤ N) (hs : 1 ≤ s) (he : (torusMeasure (Fin d)).real E ≤ b)
    (x : Fin d → UnitAddCircle) :
    (∫ y in E, ‖poly true s (simplex (Fin d) (depth d N s)) (x-y)‖
      ∂torusMeasure (Fin d)) ≤ 22528^d * ((N:ℝ)*b) * 2^(d*s) := by
  let S := simplex (Fin d) (depth d N s)
  have hc : Continuous (fun y ↦ ‖poly true s S (x-y)‖) :=
    ((poly_continuous _ _ _).comp (continuous_const.sub continuous_id)).norm
  have hK (y : Fin d → UnitAddCircle) :
      ‖poly true s S (x-y)‖ ≤ 22528^d * ((N:ℝ) * 2^(d*s)) := by
    have hh := poly_bound hs (n := depth d N s) (S := S) (Subset.refl _) (x-y)
    rw [Fintype.card_fin] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast depth_upper hN d s)
      (by positivity))
  calc
    _ ≤ (∫ _ in E, 22528^d * ((N:ℝ) * 2^(d*s)) ∂torusMeasure (Fin d)) :=
      integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_const _) hK
    _ ≤ b * (22528^d * ((N:ℝ) * 2^(d*s))) := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

theorem coarse_cost (h N s : ℕ) {b : ℝ} (hb : 0 < b) :
    22528^(h+1) * ((N:ℝ)*b) * 2^((h+1)*s) + momentCost (h+1) * 2^((h+1)*s) ≤
      coarseConstant h * Volume.load h N b * 2^((h+1)*s) := by
  have h1 : 1 ≤ Volume.load h N b := le_add_of_nonneg_right (by positivity)
  have h2 : (N:ℝ)*b ≤ Volume.load h N b := by
    unfold Volume.load
    rw [mul_assoc]
    exact (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))).trans (le_add_of_nonneg_left zero_le_one)
  rw [← add_mul, coarseConstant, add_mul _ _ (Volume.load h N b)]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left h2 (by positivity))
    (le_mul_of_one_le_right (momentCost_pos _).le h1)) (by positivity)


/-- The coarse-scale estimate. The local norms use the fixed stride four.
The reproducer may use any positive integer stride s. -/
theorem coarse_split {E : Set (Fin (h+1) → UnitAddCircle)}
    {f : (Fin (h+1) → UnitAddCircle) → ℂ}
    (hh : 1 ≤ h) (hN : 2 ≤ N) (hs : 1 ≤ s) (hb : 0 < b)
    (hE : MeasurableSet E) (he : (torusMeasure (Fin (h+1))).real E ≤ b)
    (hobs : ∀ᵐ x ∂torusMeasure (Fin (h+1)), x ∉ E → ‖f x‖ ≤ 1)
    (hf : Continuous f) (hU : 0 ≤ U)
    (hu : ∀ a ∈ simplex (Fin (h+1)) (depth (h+1) N 4),
      ∀ z, localNorm (64*(h+1)) a z f ≤ U)
    (hrepro : ∀ x, (∫ y, poly true s (simplex (Fin (h+1)) (depth (h+1) N s)) (x-y) *
      f y ∂torusMeasure (Fin (h+1))) = f x)
    (hL : (∫ x, ‖poly true s (simplex (Fin (h+1)) (depth (h+1) N s)) x‖
      ∂torusMeasure (Fin (h+1))) ≤ C * (1+(Nat.log 2 N:ℝ)/s)^h)
    (x : Fin (h+1) → UnitAddCircle) :
    ‖f x‖ ≤ C * (1+(Nat.log 2 N:ℝ)/s)^h +
      coarseConstant h * Volume.load h N b * 2^((h+1)*s) *
        Volume.height N^((h:ℝ)/(32*((h:ℝ)+1))) * U := by
  let K := poly true s (simplex (Fin (h+1)) (depth (h+1) N s))
  have hK : Continuous K := poly_continuous _ _ _
  let w := fun y ↦ ‖K (x-y)‖
  have hw : Continuous w := (hK.comp (continuous_const.sub continuous_id)).norm
  have hmass := coarse_missing_mass (by omega : 1 ≤ N) hs he x
  have hmoment := coarse_moment hh hf hU hu x s
  have hH : 0 ≤ Volume.height N := by unfold Volume.height; positivity
  have hT := mul_nonneg (Real.rpow_nonneg hH ((h:ℝ)/(32*((h:ℝ)+1)))) hU
  have ht := momentCost_pos (h+1)
  have hwgt := weighted_missing (w := w) (v := fun y ↦ ‖f y‖)
    (by omega : 1 ≤ 64*(h+1))
    (by positivity : 0 ≤ 22528^(h+1) * ((N:ℝ)*b) * 2^((h+1)*s))
    (by positivity : 0 < momentCost (h+1) * 2^((h+1)*s)) hT
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (hw.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hw.mul hf.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hw.mul (hf.norm.pow _)).integrable_of_hasCompactSupport (.of_compactSpace _))
    hmass hmoment
  refine (convolution_split hE hobs hf hK hL x (hrepro x)).trans (add_le_add_right ?_ _)
  exact hwgt.trans ((mul_le_mul_of_nonneg_right (coarse_cost h N s hb) hT).trans_eq
    (mul_assoc _ _ _).symm)

end HyperbolicCross.Kernel

