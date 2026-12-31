import HyperbolicCross.KernelResults
import HyperbolicCross.LocalScalar
import HyperbolicCross.LocalShort
import HyperbolicCross.Phase

/-!
# Resolvent and supremum estimate for the actual operators

All frequency enlargements cost only a constant at fixed dimension.
The same numerical bound can be increased to cover other local estimates.
-/

open MeasureTheory Real Finset

noncomputable section
namespace HyperbolicCross.Kernel

variable {h N : ℕ} {F : Set (Domain h)} {f : Domain h → ℂ}
variable {K A b : ℝ}

theorem extent_le {d : ℕ} (hN : 1 ≤ N) :
    (extent d 4 (depth d N 4) : ℝ) ≤ (41:ℝ)^d * 2^(d*4) * N := by
  have he : extent d 4 (depth d N 4) ≤ 41^d * 2^(d*4) * N := by
    rw [extent, mul_right_comm (41^d) (2^(d*4)), mul_assoc]
    exact Nat.mul_le_mul_left _ (depth_upper hN d 4)
  exact_mod_cast he

theorem fine_resolvent (hA : 0 < A) (he : Energy.Estimate (Fin (h+1)) (Volume.cutoff h) A)
    (hak : A ≤ K) (hk : A * (41^(h+1) * 2^((h+1)*4)) ≤ K)
    (hN : 1 ≤ N) (hf : f ∈ crossSpace (Fin (h+1)) N)
    (hF : MeasurableSet F) (hb : (μ h).real F ≤ b) (hb' : b ≤ Volume.cutoff h) :
    massOn F f ≤ K * exp (K*N*b) * massOn F (fine h N false (Fᶜ.indicator f)) := by
  let n := depth (h+1) N 4
  let R := extent (h+1) 4 n
  let T := Energy.spectrum (Fin (h+1)) R
  let σ := coeffs false 4 (region h N)
  have hc := Energy.cross_continuous hf
  have hi := hc.integrable_of_hasCompactSupport (μ := μ h) (.of_compactSpace _)
  have hr : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (by unfold R extent; positivity)
  have hh := Energy.resolvent hA he hr T (fun k h => Energy.mem_spectrum.mp h)
    σ (fun k _ => coeffs_range _ k) hc hF (hb.trans hb')
  have ha : fine h N false (F.indicator f) = Energy.multiplier T σ (F.indicator f) := by
    have hu := act_eq_multiplier false 4 (subset_refl (region h N)) (hi.indicator hF)
    rw [Fintype.card_fin] at hu
    exact hu
  rw [← fine_split false hf hF, ha]
  have hK := hA.trans_le hak
  have hm : A * ((R:ℝ) * (μ h).real F) ≤ K * N * b := by
    rw [← mul_assoc]
    refine mul_le_mul ?_ hb measureReal_nonneg (by positivity)
    apply (mul_le_mul_of_nonneg_left (extent_le (d := h+1) hN) hA.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hak (exp_le_exp.mpr hm) (exp_pos _).le hK.le) (sqrt_nonneg _))

/-- The nonlocal estimate for missing sets of bounded small measure. -/
theorem crude_input (hA : 0 < A) (he : Energy.Estimate (Fin (h+1)) (Volume.cutoff h) A)
    (hak : A ≤ K) (hk : A * (41^(h+1) * 2^((h+1)*4)) ≤ K)
    (hn : normConstant (h+1) ≤ K) (hu : normConstant (h+1) * 2^((h+1)*4) ≤ K)
    (hN : 1 ≤ N) (hf : f ∈ crossSpace (Fin (h+1)) N)
    (hF : MeasurableSet F) (hb : (μ h).real F ≤ b) (hb' : b ≤ Volume.cutoff h)
    {c : ℝ} (hc : 0 ≤ c) (hobs : ∀ᵐ x ∂μ h, x ∉ F → ‖f x‖ ≤ c) (x : Domain h) :
    let X := (Volume.height N)^h*c
    ‖f x‖ ≤ K*X + K*N*√b * (K*exp (K*N*b) * (√b*(K*X))) := by
  intro X
  have hK := hA.trans_le hak
  have hx : 0 ≤ X := by unfold X Volume.height; positivity
  have cf := Energy.cross_continuous hf
  have hi := cf.integrable_of_hasCompactSupport (μ := μ h) (.of_compactSpace _)
  have hl : ∀ᵐ y ∂μ h, ‖Fᶜ.indicator f y‖ ≤ c := by
    filter_upwards [hobs] with y hy
    by_cases h : y ∈ F
    · simpa [h] using hc
    · simpa [h] using hy h
  have ho (w : Bool) (y : Domain h) : ‖fine h N w (Fᶜ.indicator f) y‖ ≤ K * X := by
    refine (fine_observed w N (hi.indicator hF.compl) hc hl y).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hn hx
  have hm := fine_resolvent hA he hak hk hN hf hF hb hb'
  have hg := massOn_le_const hb (show 0 ≤ K*X by positivity) (ho false)
  have hp := fine_pointwise N hu hN cf hF hb x
  have hr := congrFun (sub_eq_iff_eq_add.mp (fine_split true hf hF)) x
  rw [hr, Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add (ho true x) (hp.trans ?_))
  exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hg
    (by positivity))) (by positivity)


/-- Choose one bound covering the propagation constant, the pointwise
coefficient, and any additional dimension-dependent constant. -/
theorem common_bound (h : ℕ) (D : ℝ) :
    ∃ A K : ℝ, 0 < A ∧ Energy.Estimate (Fin (h+1)) (Volume.cutoff h) A ∧
      1 ≤ K ∧ A ≤ K ∧ A * (41^(h+1) * 2^((h+1)*4)) ≤ K ∧
      normConstant (h+1) ≤ K ∧ normConstant (h+1) * 2^((h+1)*4) ≤ K ∧ D ≤ K := by
  obtain ⟨A,hA,hall⟩ := Energy.mean_square_unconditional (h+1)
  have he : Energy.Estimate (Fin (h+1)) (Volume.cutoff h) A :=
    hall _ (Fintype.card_fin _)
  let K := max (max (max 1 A) (A * (41^(h+1) * 2^((h+1)*4))))
    (max (max (normConstant (h+1)) (normConstant (h+1) * 2^((h+1)*4))) D)
  refine ⟨A, K, hA, he, ?_⟩
  unfold K
  simp only [le_max_iff, le_refl, true_or, or_true, and_self]

theorem crude (h : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ Volume.Crude h K := by
  obtain ⟨A,K,hA,he,hK,hak,hk,hn,hu,_⟩ := common_bound h 1
  obtain ⟨C,hC,hc⟩ := crude_scalar K hK
  refine ⟨C,hK.trans hC,?_⟩
  intro N hN b hb hb'
  apply controls_iff_complex.mpr
  intro f hf F hF hm c hc0 hobs x
  have hh : 0 ≤ Volume.height N ^ h * c := by unfold Volume.height; positivity
  apply (crude_input hA he hak hk hn hu (by omega : 1 ≤ N) hf hF hm hb' hc0 hobs x).trans
  exact (hc hb.le (Nat.cast_nonneg N) hh).trans_eq (by ring)

theorem short (h : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ Volume.Short h K := by
  have hu := reproduces (Fin (h+1))
  have hl := one_le_normConstant (Fintype.card (Fin (h+1)))
  exact ⟨_, by linarith only [hl], hu.short hl⟩

end HyperbolicCross.Kernel
