import HyperbolicCross.Transfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An exponential obstruction from one coordinate

Powers of a normalized geometric sum give real polynomials on a single axis.
For small exceptional mass we remove the arc around the peak. For large mass
we keep a short arc around the zero of the two-term sum. Both strips have
exactly the prescribed Haar mass.
-/

open MeasureTheory AddCircle UnitAddTorus Metric

noncomputable section

namespace HyperbolicCross

/-- A normalized Fejér peak with arbitrary positive integer length. -/
def stripPeak (n : ℕ) (t : UnitAddCircle) : ℝ :=
  ‖∑ j : Fin n, fourier (j.val : ℤ) t‖ ^ 2 / (n : ℝ) ^ 2

theorem stripPeak_nonneg (n : ℕ) (t : UnitAddCircle) : 0 ≤ stripPeak n t := by
  unfold stripPeak
  positivity

theorem stripPeak_zero {n : ℕ} (hn : 0 < n) : stripPeak n 0 = 1 := by
  simp only [stripPeak, fourier_eval_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  exact div_self (by positivity)

private def stripMode {n : ℕ} (u : Fin n × Fin n) : ℤ :=
  (u.1.val : ℤ) - u.2.val

private theorem stripPeak_expansion (n : ℕ) (t : UnitAddCircle) :
    (stripPeak n t : ℂ) =
      (∑ u : Fin n × Fin n, fourier (stripMode u) t) / (n : ℂ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [stripPeak, stripMode, Complex.ofReal_div, Complex.sq_norm, ← Complex.mul_conj,
    Complex.ofReal_pow, Complex.ofReal_natCast, map_sum, Finset.sum_mul, Finset.mul_sum,
    sub_eq_add_neg, fourier_add, fourier_neg]
  rw [Finset.sum_comm]

theorem stripPeak_le_one {n : ℕ} (hn : 0 < n) (t : UnitAddCircle) :
    stripPeak n t ≤ 1 := by
  have h : ‖∑ j : Fin n, fourier (j.val : ℤ) t‖ ≤ (n:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [fourier_apply, Circle.norm_coe, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, le_refl]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- The coefficient of a normalized sum of characters counts representations. -/
theorem character_sum_coeff {I : Type} [Fintype I] (v : I → ℤ) (c : ℂ) (k : ℤ) :
    fourierCoeff (fun x : UnitAddCircle => (∑ i, fourier (v i) x) / c) k =
      (∑ i, if k = v i then 1 else 0 : ℂ) / c := by
  let f (i : I) := fun x : UnitAddCircle => fourier (v i) x
  have hi (i : I) (_ : i ∈ Finset.univ) : Integrable (f i) haarAddCircle :=
    (fourier _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (fun x : UnitAddCircle => (∑ i, fourier (v i) x) / c) = c⁻¹ • ∑ i, f i := by
    funext x
    simp only [f, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [he, fourierCoeff.const_smul, fourierCoeff.sum _ f hi]
  simp only [f, Finset.sum_apply, fourierCoeff_fourier, Pi.single_apply, smul_eq_mul,
    div_eq_inv_mul]

private theorem stripPeak_coeff (n : ℕ) (k : ℤ) :
    fourierCoeff (fun x => (stripPeak n x : ℂ)) k =
      (∑ u : Fin n × Fin n, if k = stripMode u then 1 else 0 : ℂ) / (n:ℂ)^2 := by
  simp_rw [stripPeak_expansion]
  exact character_sum_coeff stripMode _ k

theorem stripPeak_mean {n : ℕ} (hn : 0 < n) :
    (∫ t, stripPeak n t ∂haarAddCircle) = (n:ℝ)⁻¹ := by
  have hc := stripPeak_coeff n 0
  have he (i j : Fin n) : (0 : ℤ) = stripMode (i, j) ↔ i = j := by
    simp only [stripMode, eq_comm (a := (0:ℤ)), sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  rw [Fintype.sum_prod_type] at hc
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, he, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, hc, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [sq, ← div_div, div_self (by exact_mod_cast hn.ne'), one_div]

theorem stripPeak_support {n : ℕ} {k : ℤ} (hk : n - 1 < k.natAbs) :
    fourierCoeff (fun x => (stripPeak n x : ℂ)) k = 0 := by
  rw [stripPeak_coeff, Finset.sum_eq_zero, zero_div]
  intro u _
  exact ite_eq_right (by unfold stripMode; omega)

/-- The outermost positive mode occurs once, also for the constant peak n = 1. -/
theorem stripPeak_top {n : ℕ} (hn : 0 < n) :
    fourierCoeff (fun x => (stripPeak n x : ℂ)) ((n - 1 : ℕ) : ℤ) = 1 / (n:ℂ)^2 := by
  let u : Fin n × Fin n := (⟨n-1, by omega⟩, ⟨0, hn⟩)
  rw [stripPeak_coeff, Finset.sum_eq_single u]
  · simp [stripMode, u]
  · intro v _ hv
    apply ite_eq_right
    intro he
    unfold stripMode at he
    exact hv (Prod.ext (Fin.ext (by dsimp [u]; omega)) (Fin.ext (by dsimp [u]; omega)))
  · simp

theorem stripPeak_degree {n : ℕ} (hn : 0 < n) :
    (∀ k : ℤ, n - 1 < k.natAbs → fourierCoeff (fun x => (stripPeak n x : ℂ)) k = 0) ∧
    fourierCoeff (fun x => (stripPeak n x : ℂ)) ((n - 1 : ℕ) : ℤ) ≠ 0 := by
  refine ⟨fun _ hk => stripPeak_support hk, ?_⟩
  rw [stripPeak_top hn]
  exact div_ne_zero one_ne_zero (pow_ne_zero _ (by exact_mod_cast hn.ne'))

private theorem fourier_prod {α : Type} (s : Finset α) (k : α → ℤ)
    (t : UnitAddCircle) : (∏ i ∈ s, fourier (k i) t) = fourier (∑ i ∈ s, k i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, fourier_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, fourier_add, ih]

variable {ι : Type} [Fintype ι] {N : ℕ}

private theorem axis_mode_mem (j : ι) (hN : 1 ≤ N) {k : ℤ} (hk : k.natAbs ≤ N) :
    (fun x : ι → UnitAddCircle => fourier k (x j)) ∈ crossSpace ι N := by
  classical
  let v (i : ι) : ℤ := if i = j then k else 0
  apply Submodule.subset_span
  refine ⟨v, ?_, ?_⟩
  · rw [Fintype.prod_eq_single j]
    · simpa only [v, ite_true] using max_le hN hk
    · intro i hi
      simp [v, hi]
  · funext x
    simp only [mFourier, ContinuousMap.coe_mk]
    rw [Fintype.prod_eq_single j]
    · simp [v]
    · intro i hi
      simp only [v, ite_eq_right hi, fourier_zero]

/-- Every factor contributes a frequency difference of size at most n−1. -/
theorem stripPeak_pow_mem (j : ι) (hN : 1 ≤ N) (n p : ℕ) (hp : p * (n - 1) ≤ N) :
    (fun x : ι → UnitAddCircle => ((stripPeak n (x j) ^ p : ℝ) : ℂ)) ∈
      crossSpace ι N := by
  let freq (u : Fin p → Fin n × Fin n) := ∑ i, stripMode (u i)
  have he : (fun x : ι → UnitAddCircle => ((stripPeak n (x j) ^ p : ℝ) : ℂ)) =
      (((n : ℂ) ^ 2) ^ p)⁻¹ •
      ∑ u : Fin p → Fin n × Fin n, (fun x : ι → UnitAddCircle => fourier (freq u) (x j)) := by
    funext x
    rw [Complex.ofReal_pow, stripPeak_expansion, div_pow, div_eq_inv_mul, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply]
    have h := Fintype.prod_sum (κ := fun _ : Fin p => Fin n × Fin n)
      (fun _ u => fourier (stripMode u) (x j))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, fourier_prod] at h
    rw [h]
  rw [he]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun u _ => axis_mode_mem j hN ?_))
  unfold freq
  refine (Int.natAbs_sum_le _ _).trans (le_trans ?_ hp)
  calc
    _ ≤ ∑ _i : Fin p, (n - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold stripMode
      omega
    _ = _ := by simp

/-- The angular distance to 1 controls the chord in both directions. -/
private theorem fourier_chord (t : UnitAddCircle) :
    4 * ‖t‖ ≤ ‖fourier 1 t - 1‖ ∧ ‖fourier 1 t - 1‖ ≤ 8 * ‖t‖ := by
  obtain ⟨x, hx, ht⟩ : ∃ x : ℝ, (x : UnitAddCircle) = t ∧ |x| = ‖t‖ := by
    induction t using QuotientAddGroup.induction_on with
    | _ y =>
      refine ⟨y - (round y : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
      have hround : ((round y : ℝ) : UnitAddCircle) = 0 := by
        rw [show (round y : ℝ) = round y • (1 : ℝ) by simp, AddCircle.coe_zsmul,
          AddCircle.coe_period, smul_zero]
      rw [AddCircle.coe_sub, hround, sub_zero]
  have hhalf : |x| ≤ 1 / 2 := by
    rw [ht]
    simpa only [abs_one] using AddCircle.norm_le_half_period 1 (x := t) one_ne_zero
  have he : fourier 1 t = Complex.exp (Complex.I * ↑(2 * Real.pi * x)) := by
    rw [← hx, fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [he, ← ht]
  constructor
  · have hπ := Real.pi_pos
    have hu : |Real.pi * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hπ]
      nlinarith
    have hl := Real.mul_abs_le_abs_sin hu
    rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at hl
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show 2 * Real.pi * x / 2 = Real.pi * x by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hl]
  · refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

/-- Elementary decay in the distance from the central point. -/
theorem stripPeak_decay {n : ℕ} (hn : 0 < n) {t : UnitAddCircle} (ht : t ≠ 0) :
    stripPeak n t ≤ min 1 (((2:ℝ) * n * ‖t‖)^2)⁻¹ := by
  let z := fourier 1 t
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hs : (∑ j : Fin n, fourier (j.val : ℤ) t) = ∑ j ∈ Finset.range n, z ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z, fourier_apply, Nat.cast_smul_eq_nsmul, one_zsmul,
      toCircle_nsmul, Circle.coe_pow]
  let S := ∑ j ∈ Finset.range n, z ^ j
  have hgeom : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    unfold S
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)
  have hchord : 4 * ‖t‖ ≤ ‖z - 1‖ := (fourier_chord t).1
  have hbound : ‖S‖ * (2 * ‖t‖) ≤ 1 := by
    linarith only [(mul_le_mul_of_nonneg_left hchord (norm_nonneg S)).trans hgeom]
  have htp := norm_pos_iff.mpr ht
  refine le_min (stripPeak_le_one hn t) ?_
  rw [stripPeak, hs, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (‖S‖ * (2 * ‖t‖))^2 * (n:ℝ)^2 := by unfold S; ring
    _ ≤ 1 * (n:ℝ)^2 := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by positivity) hbound) (by positivity)

/-- Away from the central arc the geometric sum is small. -/
theorem stripPeak_off_arc {n : ℕ} {b : ℝ} (hb : 0 < b) (hn : 2 / b ≤ (n : ℝ))
    (t : UnitAddCircle) (ht : b / 2 ≤ ‖t‖) : stripPeak n t ≤ 1 / 4 := by
  have hn' := (show 0 < 2 / b by positivity).trans_le hn
  have ht' : 0 < ‖t‖ := by linarith
  have hlarge : 2 ≤ (2:ℝ) * n * ‖t‖ := by
    have hnb := (div_le_iff₀ hb).mp hn
    nlinarith only [hnb, mul_le_mul_of_nonneg_left ht hn'.le]
  apply (le_min_iff.mp (stripPeak_decay (by exact_mod_cast hn' : 0 < n)
    (norm_pos_iff.mp ht'))).2.trans
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by rw [show (4:ℝ) = 2^2 by norm_num]; exact pow_le_pow_left₀ (by norm_num) hlarge 2)

private def halfTurn : UnitAddCircle := ↑((1 : ℝ) / 2)

/-- The two-term geometric sum vanishes at a half-turn. -/
private theorem stripPeak_near_zero {b : ℝ} (hb : 3 / 4 ≤ b) (hb' : b < 1)
    (t : UnitAddCircle) (ht : ‖halfTurn + t‖ ≤ (1 - b) / 2) :
    stripPeak 2 t ≤ 1 - b := by
  have he : fourier 1 (halfTurn + t) = -fourier 1 t := by
    rw [add_comm]
    simpa only [halfTurn, Int.cast_one, div_one] using
      fourier_add_half_inv_index (n := 1) one_ne_zero zero_lt_one t
  have hu : ‖1 + fourier 1 t‖ ≤ 4 * (1 - b) := calc
    _ = ‖fourier 1 (halfTurn + t) - 1‖ := by rw [he, show -fourier 1 t - 1 =
      -(1 + fourier 1 t) by ring, norm_neg]
    _ ≤ 8 * ‖halfTurn + t‖ := (fourier_chord _).2
    _ ≤ _ := by linarith
  have hs : (∑ j : Fin 2, fourier (j.val : ℤ) t) = 1 + fourier 1 t := by
    rw [Fin.sum_univ_two]
    norm_num [fourier_zero]
  rw [stripPeak, hs, div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb'.le)]

/-- The probability of a centered closed arc is its length up to one period. -/
private theorem arc_mass {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    haarAddCircle.real (closedBall (0 : UnitAddCircle) (b / 2)) = b := by
  have hv : (volume : Measure UnitAddCircle) = haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hv, measureReal_def, AddCircle.volume_closedBall 1,
    show 2 * (b / 2) = b by ring, min_eq_right hb', ENNReal.toReal_ofReal hb]

variable {b B : ℝ} [Nonempty ι]

/-- Pull a one-dimensional exceptional set back along a coordinate projection
and evaluate the control inequality at the peak. -/
private theorem Controls.strip_peak (h : Controls ι N b B) (hN : 1 ≤ N)
    {n p : ℕ} (hn : 0 < n) (hp : p * (n - 1) ≤ N)
    {E : Set UnitAddCircle} (hE : MeasurableSet E) (hm : haarAddCircle.real E = b)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ t, t ∉ E → stripPeak n t ≤ c) :
    1 ≤ B * c ^ p := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  let F : Set (ι → UnitAddCircle) := Function.eval j ⁻¹' E
  have hproj : MeasurePreserving (Function.eval j) (torusMeasure ι) haarAddCircle :=
    measurePreserving_eval _ j
  have hF : MeasurableSet F := hproj.measurable hE
  have hmass : (torusMeasure ι).real F ≤ b := by
    unfold F
    rw [measureReal_def, hproj.measure_preimage hE.nullMeasurableSet]
    exact hm.le
  have hout : ∀ᵐ x ∂torusMeasure ι, x ∉ F → |stripPeak n (x j) ^ p| ≤ c ^ p := by
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [abs_of_nonneg (pow_nonneg (stripPeak_nonneg _ _) _)]
    exact pow_le_pow_left₀ (stripPeak_nonneg _ _) (hbound (x j) hx) p
  have ht := h (fun x => stripPeak n (x j) ^ p) (stripPeak_pow_mem j hN n p hp)
    F hF hmass (c ^ p) (pow_nonneg hc p) hout 0
  simpa only [Pi.zero_apply, stripPeak_zero hn, one_pow, abs_one] using ht

/-- The best constant is at least 4^p whenever the arc is wide enough
for a peak of length n and its p-th power fits the cross. -/
theorem Controls.geometric_lower (h : Controls ι N b B) (hN : 1 ≤ N)
    (hb : 0 < b) (hb' : b < 1) {n p : ℕ} (hn : 2 / b ≤ (n : ℝ))
    (hp : p * (n - 1) ≤ N) : (4 : ℝ) ^ p ≤ B := by
  have hn' : 0 < n := Nat.cast_pos.mp ((show 0 < 2 / b by positivity).trans_le hn)
  have he : 1 ≤ B * (1 / 4 : ℝ) ^ p := by
    refine h.strip_peak hN hn' hp measurableSet_closedBall (arc_mass hb.le hb'.le)
      (by norm_num) ?_
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    exact stripPeak_off_arc hb hn t (le_of_not_ge ht)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul] at he
  exact he

/-- Keeping a short arc around the zero gives the stronger endpoint bound. -/
theorem Controls.short_arc_lower (h : Controls ι N b B) (hN : 1 ≤ N)
    (hb : 3 / 4 ≤ b) (hb' : b < 1) : (1 / (1 - b)) ^ N ≤ B := by
  let A := (fun t => halfTurn + t) ⁻¹' closedBall (0 : UnitAddCircle) ((1 - b) / 2)
  have hA : MeasurableSet A := by
    unfold A
    apply measurableSet_closedBall.preimage
    fun_prop
  have hmass : haarAddCircle.real Aᶜ = b := by
    rw [measureReal_compl hA, probReal_univ]
    have hm : haarAddCircle.real A = 1 - b := by
      unfold A
      rw [measureReal_def, measure_preimage_add]
      exact arc_mass (by linarith : 0 ≤ 1 - b) (by linarith)
    rw [hm, sub_sub_cancel]
  have he : 1 ≤ B * (1 - b) ^ N := by
    refine h.strip_peak hN (n := 2) (by norm_num) (by simp) hA.compl hmass
      (by linarith) ?_
    intro t ht
    apply stripPeak_near_zero hb hb'
    have hmem : halfTurn + t ∈ closedBall (0 : UnitAddCircle) ((1 - b) / 2) :=
      not_not.mp ht
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  rw [div_pow, one_pow, div_le_iff₀ (pow_pos (sub_pos.mpr hb') _)]
  exact he

/-- Choosing n by rounding 2/b upwards leaves n−1 strictly below 2/b. -/
theorem Controls.linear_exponent_lower (h : Controls ι N b B) (hN : 1 ≤ N)
    (hb : 0 < b) (hb' : b < 1) :
    Real.exp (Real.log 4 / 2 * N * b) ≤ 4 * B := by
  let n := ⌈2 / b⌉₊
  let d := n - 1
  let p := N / d
  have hn : 2 / b ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : 1 < n := by
    have hu : 1 < 2 / b := (lt_div_iff₀ hb).mpr (by linarith)
    exact_mod_cast hu.trans_le hn
  have hd : 0 < d := Nat.sub_pos_of_lt hn'
  have hsize : (d : ℝ) * b ≤ 2 := by
    have hceil : (n : ℝ) < 2 / b + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiff : (d : ℝ) = n - (1 : ℝ) := by
      unfold d
      rw [Nat.cast_sub hn'.le, Nat.cast_one]
    rw [← le_div_iff₀ hb, hdiff]
    linarith only [hceil]
  have hp : (N : ℝ) ≤ (d : ℝ) * ((p : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N hd).le
  have hpb : (N : ℝ) * b ≤ 2 * ((p : ℝ) + 1) := calc
    _ ≤ (d : ℝ) * ((p : ℝ) + 1) * b := mul_le_mul_of_nonneg_right hp hb.le
    _ = (d : ℝ) * b * ((p : ℝ) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpow : (4 : ℝ) ^ p ≤ B := h.geometric_lower hN hb hb' hn (Nat.div_mul_le_self N d)
  calc
    _ ≤ Real.exp (((p + 1 : ℕ) : ℝ) * Real.log 4) := by
      rw [Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_left hpb h4.le]
    _ = 4 * (4 : ℝ) ^ p := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)

/-- Exponential lower bound for every mass strictly between 0 and 1.
The constants are independent of dimension, bandwidth and exceptional mass. -/
theorem Controls.exponential_lower (h : Controls ι N b B) (hN : 1 ≤ N)
    (hb : 0 < b) (hb' : b < 1) :
    Real.exp (Real.log 4 / 8 * N * Real.log (1 / (1 - b))) ≤ 4 * B := by
  have hc : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hden := sub_pos.mpr hb'
  rcases le_total b (3 / 4) with hsmall | hlarge
  · have hlog : Real.log (1 / (1 - b)) ≤ 4 * b := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hden]
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hsmall)]
    refine le_trans ?_ (h.linear_exponent_lower hN hb hb')
    rw [Real.exp_le_exp]
    have hpos : 0 ≤ Real.log 4 / 8 * N := by positivity
    exact (mul_le_mul_of_nonneg_left hlog hpos).trans_eq (by ring)
  · have hr : 1 ≤ 1 / (1 - b) := (one_le_div hden).mpr (by linarith)
    have hlog := Real.log_nonneg hr
    have hcoeff : Real.log 4 / 8 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hlower := h.short_arc_lower hN hlarge hb'
    calc
      _ ≤ Real.exp ((N : ℝ) * Real.log (1 / (1 - b))) := by
        rw [Real.exp_le_exp, mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hcoeff
      _ = (1 / (1 - b)) ^ N := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ ≤ B := hlower
      _ ≤ _ := le_mul_of_one_le_left ((by positivity : 0 ≤ (1 / (1 - b)) ^ N).trans hlower)
        (by norm_num)

end HyperbolicCross
