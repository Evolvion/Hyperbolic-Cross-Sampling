import HyperbolicCross.LocalSup

/-!
# The local inequalities before absorption

The dense and sparse estimates apply to the same restriction of the
function. The positive multiplier is used only in the resolvent.
-/

open MeasureTheory Real Finset

noncomputable section
namespace HyperbolicCross.Kernel

variable {h N : ℕ} {S E F : Set (Domain h)} {f : Domain h → ℂ}
variable {b l K M A Y : ℝ}

theorem complement_split (w : Bool) (N : ℕ)
    (hf : Continuous f) (hS : MeasurableSet S) (hE : MeasurableSet E) (hs : S ⊆ E) :
    fine h N w ((E \ S)ᶜ.indicator f) =
      fine h N w (Eᶜ.indicator f) + fine h N w (S.indicator f) := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ h) (.of_compactSpace _)
  funext x
  simp only [Pi.add_apply, fine, act]
  rw [← integral_add (poly_integrable _ _ _ (hi.indicator hE.compl) _)
    (poly_integrable _ _ _ (hi.indicator hS) _)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ S
  · simp [hy, hs hy]
  · by_cases he : y ∈ E <;> simp [hy, he]

abbrev midBound (h N : ℕ) (b l M K : ℝ) :=
  let p := ((64*(h+1) : ℕ) : ℝ)
  K*(Volume.height N)^((h:ℝ)-1/2) +
    K*l^(1-1/(2*p))*(Volume.load h N b)^(1/(2*p))*M

theorem local_outside (hh : 1 ≤ h) (hN : 1 ≤ N) (hl : 0 < l)
    (hkg : gainConstant h ≤ K) (hks : sparseConstant (h+1) (64*(h+1)) ≤ K)
    (hf : Continuous f) (hfm : ∀ x, ‖f x‖ ≤ M)
    (hE : MeasurableSet E) (he : (μ h).real E ≤ b)
    (hobs : ∀ᵐ x ∂μ h, x ∉ E → ‖f x‖ ≤ 1) (hS : MeasurableSet S) (hs : S ⊆ E)
    (hd : ∀ j ∈ region h N, ∀ z, scale j * (∫ y in S, bump j z y ^ 4 ∂μ h) ≤ l)
    (w : Bool) : uniformLocal h N (fine h N w ((E \ S)ᶜ.indicator f)) (midBound h N b l M K) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfm 0)
  have hi := hf.integrable_of_hasCompactSupport (μ := μ h) (.of_compactSpace _)
  have hu : ∀ᵐ x ∂μ h, ‖Eᶜ.indicator f x‖ ≤ 1 := by
    filter_upwards [hobs] with x hx
    by_cases h : x ∈ E
    · simp [h]
    · simpa [h] using hx h
  have hb : 0 ≤ b := measureReal_nonneg.trans he
  have ha := zero_lt_one.trans_le (load_ge h N hb)
  have hp : 1 ≤ 64*(h+1) := by omega
  intro a had z
  rw [complement_split w N hf hS hE hs]
  apply (localNorm_add hp a z (fine_continuous w N (hi.indicator hE.compl))
    (fine_continuous w N (hi.indicator hS))).trans
  unfold midBound
  apply add_le_add
  · exact (local_gain hh w (hi.indicator hE.compl) hu had z).trans
      (mul_le_mul_of_nonneg_right hkg (Real.rpow_nonneg (by unfold Volume.height; positivity) _))
  · rw [fine, act_indicator _ _ _ _ hS]
    apply (local_sparse w hp hl ha hM hf hfm hS ((measureReal_mono hs).trans he)
      (load_depth h hN hb) hd had z).trans
    gcongr

/-- The density and volume factors when the squared mass is square-rooted. -/
theorem dense_factor (ha : 0 ≤ A) (hl : 0 < l) (hb : 0 ≤ b) (hY : 0 ≤ Y) :
    √((2*b/l)*(2*A/l)^(1/4:ℝ)*Y^2) ≤ 2 * √b * A^((1:ℝ)/8) * l^(-(5:ℝ)/8) * Y := by
  have hp : (A^((1:ℝ)/8))^2 = A^((1:ℝ)/4) := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have hq : (l^(-(5:ℝ)/8))^2 = (l^((1:ℝ)/4)*l)⁻¹ := by
    rw [← Real.rpow_mul_natCast hl.le,
      show (-(5:ℝ)/8) * (↑(2:ℕ):ℝ) = -(1/4 + 1) by norm_num,
      Real.rpow_neg hl.le, Real.rpow_add_one hl.ne']
  have ht : (2:ℝ) ^ ((1:ℝ)/4) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Real.div_rpow (by positivity : 0 ≤ 2*A) hl.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hb, hp, hq]
  calc
    _ ≤ 2*b/l * (2 * A^((1:ℝ)/4) / l^((1:ℝ)/4)) * Y^2 := by gcongr
    _ = _ := by rw [mul_inv]; ring

/-- The dense estimate for the set produced by the removal argument. -/
theorem dense_bound (hA : 0 < A) (he : Energy.Estimate (Fin (h+1)) (Volume.cutoff h) A)
    (hak : A ≤ K) (hk : A * (41^(h+1) * 2^((h+1)*4)) ≤ K)
    (hN : 1 ≤ N) (hf : f ∈ crossSpace (Fin (h+1)) N)
    (hF : MeasurableSet F) (hb : (μ h).real F ≤ b) (hb' : b ≤ Volume.cutoff h)
    (hl : 0 < l) (hY : 0 ≤ Y)
    (hd : massOn F (fine h N false (Fᶜ.indicator f)) ≤
      √((2*b/l)*(2*Volume.load h N b/l)^(1/4:ℝ)*Y^2)) :
    massOn F f ≤ K * exp (K*N*b) *
      (2 * √b * (Volume.load h N b)^((1:ℝ)/8) * l^(-(5:ℝ)/8) * Y) := by
  have hb0 := measureReal_nonneg.trans hb
  have ha := zero_le_one.trans (load_ge h N hb0)
  have hK := hA.trans_le hak
  exact (fine_resolvent hA he hak hk hN hf hF hb hb').trans
    (mul_le_mul_of_nonneg_left (hd.trans (dense_factor ha hl hb0 hY)) (by positivity))

theorem local_combine (hN : 1 ≤ N) (hK : 1 ≤ K) (hA : 0 < A)
    (he : Energy.Estimate (Fin (h+1)) (Volume.cutoff h) A)
    (hak : A ≤ K) (hk : A * (41^(h+1) * 2^((h+1)*4)) ≤ K)
    (hn : normConstant (h+1) * 2^((h+1)*4) ≤ K) (hf : f ∈ crossSpace (Fin (h+1)) N)
    (hF : MeasurableSet F) (hb : (μ h).real F ≤ b) (hb' : b ≤ Volume.cutoff h)
    (hloc : uniformLocal h N (fine h N true (Fᶜ.indicator f)) Y)
    {R : ℝ} (hd : massOn F (fine h N false (Fᶜ.indicator f)) ≤ R) :
    uniformLocal h N f (Y + K*N*√b * (K*exp (K*N*b) * R)) := by
  have cf := Energy.cross_continuous hf
  have hi := cf.integrable_of_hasCompactSupport (μ := μ h) (.of_compactSpace _)
  have hm := (fine_resolvent hA he hak hk hN hf hF hb hb').trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have hr := sub_eq_iff_eq_add.mp (fine_split true hf hF)
  have hp : 1 ≤ 64*(h+1) := by omega
  intro a ha z
  conv_lhs => rw [hr]
  apply (localNorm_add hp a z (fine_continuous true N (hi.indicator hF.compl))
    (fine_continuous true N (hi.indicator hF))).trans
  refine add_le_add (hloc a ha z) ?_
  have hR : 0 ≤ R := (sqrt_nonneg _).trans hd
  refine localNorm_le hp a z (by positivity)
    (fine_continuous true N (hi.indicator hF)) fun x => ?_
  exact (fine_pointwise N hn hN cf hF hb x).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))


/-- The master estimate with the supremum over all centres and shapes.
The constant is uniform in the degree, the polynomial, and the density. -/
theorem master_sup (hh : 1 ≤ h) :
    ∃ C : ℝ, 1 ≤ C ∧ normConstant (h+1) ≤ C ∧ coarseConstant h ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → b ≤ Volume.cutoff h →
      ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ f ∈ crossSpace (Fin (h+1)) N,
      ∀ E, MeasurableSet E → (μ h).real E ≤ b →
        (∀ᵐ x ∂μ h, x ∉ E → ‖f x‖ ≤ 1) →
        supLocal N f ≤ C * exp (C * Volume.load h N b) *
          (l^(-(5:ℝ)/8) * (Volume.height N)^((h:ℝ)-1/2) + l^((1:ℝ)/4) * supAbs f) := by
  let P := 64*(h+1)
  let D := max (max (gainConstant h) (sparseConstant (h+1) P)) (coarseConstant h)
  obtain ⟨A,K,hA,he,hK,hak,hk,hn,hu,hD⟩ := common_bound h D
  obtain ⟨C,hC,hscalar⟩ := local_scalar K hK
  have hc := hK.trans hC
  have hg := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have hp := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hw : coarseConstant h ≤ C := (le_max_right _ _).trans (hD.trans hC)
  refine ⟨C,hc,hn.trans hC,hw,?_⟩
  intro N hN b hb hb' l hl hl1 f hf E hE hvol hobs
  have hN1 : 1 ≤ N := by omega
  have hco := Energy.cross_continuous hf
  let M := supAbs f
  obtain ⟨_, hfm, hM⟩ := supAbs_spec hco
  let X := (Volume.height N)^((h:ℝ)-1/2)
  have hX : 0 ≤ X := by unfold X Volume.height; positivity
  let Y := midBound h N b l M K
  have hL := load_ge h N hb.le
  have hY : 0 ≤ Y := by unfold Y midBound Volume.height; positivity
  obtain ⟨S,hS,hsub,hsmall,hdense⟩ := select_region hN1 hl hE hvol
  have hloc := local_outside hh hN1 hl hg hp hco hfm hE hvol hobs hS hsub hsmall
  let F := E \ S
  have hF : MeasurableSet F := hE.diff hS
  have hFb : (μ h).real F ≤ b := (measureReal_mono Set.sdiff_subset).trans hvol
  have hi := hco.integrable_of_hasCompactSupport (μ := μ h) (.of_compactSpace _)
  have hd := hdense _ (fine_continuous false N (hi.indicator hF.compl)) Y (hloc false)
  let U := Y + K*N*√b * (K*exp (K*N*b) * √((2*b/l)*(2*Volume.load h N b/l)^(1/4:ℝ)*Y^2))
  have hlU : uniformLocal h N f U :=
    local_combine hN1 hK hA he hak hk hu hf hF hFb hb' (hloc true) hd
  have hP : (4:ℝ) ≤ (P:ℝ) := by exact_mod_cast (show 4 ≤ P by unfold P; omega)
  exact (supLocal_le hlU).trans
    (hscalar hL hl hl1 hb.le (Nat.cast_nonneg N) (load_mul h N hb.le) hP hM hX hY le_rfl)

/-- Both scalar inequalities hold for the same two suprema. -/
theorem volume_local (hh : 1 ≤ h) : ∃ C : ℝ, 1 ≤ C ∧ Volume.Local h C := by
  obtain ⟨C, hC, hn, hw, hmaster⟩ := master_sup hh
  refine ⟨C, hC, ?_⟩
  intro N hN b hb hb' s hs l hl hl1 f hf E hE hvol hobs
  have hc := Energy.cross_continuous hf
  obtain ⟨_, hfm, hM⟩ := supAbs_spec hc
  have hU := (supLocal_spec N hc).2
  refine ⟨supAbs f, supLocal N f, hM, hU, hfm,
    hmaster N hN b hb hb' l hl hl1 f hf E hE hvol hobs, ?_⟩
  apply (split_sup hh hN hs hb hf hE hvol hobs).trans
  have hz : 0 ≤ Volume.height N := by unfold Volume.height; positivity
  have hL := load_ge h N hb.le
  gcongr

end HyperbolicCross.Kernel
