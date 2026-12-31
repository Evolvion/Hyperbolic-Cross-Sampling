import HyperbolicCross.Upper

/-!
# Sampling at logarithmic oversampling budgets

Write r = m/N. Rounding a small positive power of r upwards gives an integer
radix b. The depth is one more than the integer logarithm of N in that radix.
The excess exponent ε pays both for rounding and for the factors of b in the
tensor count. The threshold on N is uniform in the sample budget m.
-/

open Filter

noncomputable section

namespace HyperbolicCross

/-- Two bounds on depth. The first is used to count points and the second
retains the dependence on the oversampling ratio in the loss. -/
private theorem log_depth_bounds {e δ L R : ℝ} (he : 0 ≤ e) (hδ : 0 < δ)
    (hL : 1 ≤ L) (hR : 1 ≤ R) (h : e * (δ * R) ≤ L) :
    e + 2 ≤ (2 + 2 / δ) * L ∧
    e + 2 ≤ (2 + 2 / δ) * (1 + L / (1 + R)) := by
  have hL₀ : 0 ≤ L := by linarith
  have hR₀ : 0 < 1 + R := by linarith
  have hd : e ≤ 2 / δ * (L / (1 + R)) := by
    rw [← mul_div_assoc, le_div_iff₀ hR₀, div_mul_eq_mul_div, le_div_iff₀ hδ]
    calc
      _ ≤ e * (2 * R) * δ := by gcongr; linarith
      _ = 2 * (e * (δ * R)) := by ring
      _ ≤ 2 * L := by gcongr
  have hδ₀ : 0 ≤ 2 / δ := by positivity
  have hq : 0 ≤ L / (1 + R) := div_nonneg hL₀ hR₀.le
  constructor
  · have h' := hd.trans (mul_le_mul_of_nonneg_left
      (div_le_self hL₀ (by linarith : 1 ≤ 1 + R)) hδ₀)
    linarith only [h', hL]
  · linarith only [hd, hδ₀, hq]

/-- At the rounded radix, even when b exceeds N, the full grid covers N and
the last radix power is at most N times b. -/
private theorem log_grid {N : ℕ} (hN : 0 < N) (hL : 1 ≤ Real.log N)
    {r δ : ℝ} (hr : 1 < r) (hR : 1 ≤ Real.log r) (hδ : 0 < δ) :
    let b := ⌈r ^ δ⌉₊
    let P := Nat.log b N + 1
    2 ≤ b ∧ N ≤ b ^ P ∧ b ^ P ≤ N * b ∧ (b : ℝ) ≤ 2 * r ^ δ ∧
    (P : ℝ) + 1 ≤ (2 + 2 / δ) * Real.log N ∧
    (P : ℝ) + 1 ≤ (2 + 2 / δ) * (1 + Real.log N / (1 + Real.log r)) := by
  intro b P
  have hr₀ : 0 < r := by linarith
  have hpow := Real.one_lt_rpow hr hδ
  have hlow : r ^ δ ≤ (b : ℝ) := Nat.le_ceil _
  have hb : 1 < b := by exact_mod_cast hpow.trans_le hlow
  have hhigh : (b : ℝ) ≤ 2 * r ^ δ := by
    have hu : (b : ℝ) < r ^ δ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hu, hpow]
  have hbase := Nat.pow_log_le_self b hN.ne'
  have hlog := Real.log_le_log (by positivity)
    (show (b : ℝ) ^ Nat.log b N ≤ N by exact_mod_cast hbase)
  rw [Real.log_pow] at hlog
  have hlogb := Real.log_le_log (by positivity) hlow
  rw [Real.log_rpow hr₀] at hlogb
  have hdepth := log_depth_bounds (by positivity : 0 ≤ (Nat.log b N : ℝ)) hδ hL hR
    ((mul_le_mul_of_nonneg_left hlogb (by positivity)).trans hlog)
  refine ⟨hb, (Nat.lt_pow_succ_log_self hb N).le, ?_, hhigh, ?_⟩
  · rw [show P = Nat.log b N + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right _ hbase
  · have he : (P : ℝ) + 1 = (Nat.log b N : ℝ) + 2 := by
      unfold P
      push_cast
      ring
    rwa [he]

/-- Choose δ so that a half of the excess log exponent remains available
to absorb the fixed multiplicative constant G. -/
private theorem log_absorb {h : ℕ} {ε δ L r G : ℝ} (hε : 0 < ε)
    (hδ : δ = ε / (2 * ((h : ℝ) + ε) * ((h : ℝ) + 1)))
    (hL : 0 < L) (hr : 0 < r) (hmin : L ^ ((h : ℝ) + ε) ≤ r)
    (hG : G ≤ L ^ (ε / 2)) :
    G * L ^ h * r ^ (δ * ((h : ℝ) + 1)) ≤ r := by
  let t := δ * ((h : ℝ) + 1)
  have he : ((h : ℝ) + ε) * (1 - t) = (h : ℝ) + ε / 2 := by
    unfold t
    rw [hδ]
    field_simp
    ring
  have ht : 0 ≤ 1 - t :=
    nonneg_of_mul_nonneg_right (he.trans_ge (by positivity)) (by positivity)
  have hmain : G * L ^ h ≤ r ^ (1 - t) := calc
    _ ≤ L ^ (ε / 2) * L ^ h := mul_le_mul_of_nonneg_right hG (by positivity)
    _ = (L ^ ((h : ℝ) + ε)) ^ (1 - t) := by
      rw [← Real.rpow_mul hL.le, he, Real.rpow_add hL, Real.rpow_natCast, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hmin ht
  change G * L ^ h * r ^ t ≤ r
  calc
    _ ≤ r ^ (1 - t) * r ^ t := mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = r := by rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]

/-- Count the grid after rounding. Raising the depth by one contributes
one radix factor in addition to the h factors in pointBudget. -/
private theorem log_point_budget {b P h N : ℕ} {K L r δ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hr : 0 < r)
    (hP : b ^ P ≤ N * b) (hb : (b : ℝ) ≤ 2 * r ^ δ)
    (hdepth : (P : ℝ) + 1 ≤ K * L)
    (hcount : 4 * (8 * K) ^ h * 2 ^ (h + 1) * L ^ h * r ^ (δ * ((h : ℝ) + 1)) ≤ r) :
    (pointBudget b P h : ℝ) ≤ (N : ℝ) * r := by
  have hexp : (r ^ δ) ^ (h + 1) = r ^ (δ * ((h : ℝ) + 1)) := by
    rw [← Real.rpow_mul_natCast hr.le, Nat.cast_add, Nat.cast_one]
  have hP' : (b : ℝ) ^ P ≤ (N : ℝ) * b := by exact_mod_cast hP
  unfold pointBudget
  push_cast
  rw [pow_add]
  calc
    _ ≤ 4 * (8 * (K * L)) ^ h * (((N : ℝ) * b) * (b : ℝ) ^ h) := by gcongr
    _ = (N : ℝ) * (4 * (8 * K) ^ h * L ^ h * (b : ℝ) ^ (h + 1)) := by
      rw [← mul_assoc 8 K L, mul_pow (8 * K), pow_succ]
      ring
    _ ≤ (N : ℝ) * (4 * (8 * K) ^ h * L ^ h * (2 * r ^ δ) ^ (h + 1)) := by gcongr
    _ = (N : ℝ) * (4 * (8 * K) ^ h * 2 ^ (h + 1) * L ^ h *
        r ^ (δ * ((h : ℝ) + 1))) := by
      rw [mul_pow 2, hexp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)

/-- The choices of radix and depth work simultaneously for every admissible
budget at each sufficiently large bandwidth. -/
theorem upper_log_parameters {h : ℕ} {ε : ℝ} (hε : 0 < ε) :
    let δ := ε / (2 * ((h : ℝ) + ε) * ((h : ℝ) + 1))
    let K := 2 + 2 / δ
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, (N : ℝ) * (Real.log N) ^ ((h : ℝ) + ε) ≤ (m : ℝ) →
      ∃ b P : ℕ, 2 ≤ b ∧ N ≤ b ^ P ∧ pointBudget b P h ≤ m ∧
        lossBudget P h ≤ 3 * (6 * K) ^ h *
          (1 + Real.log N / (1 + Real.log ((m : ℝ) / N))) ^ h := by
  intro δ K
  let G := 4 * (8 * K) ^ h * 2 ^ (h + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hK : 0 < K := by unfold K; positivity
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbudget : ∀ᶠ N : ℕ in atTop, Real.exp 1 ≤ (Real.log N) ^ ((h : ℝ) + ε) :=
    ((tendsto_rpow_atTop (show 0 < (h : ℝ) + ε by positivity)).comp hlog).eventually
      (eventually_ge_atTop _)
  have hfixed : ∀ᶠ N : ℕ in atTop, G ≤ (Real.log N) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).comp hlog).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 1),
    hbudget, hfixed] with N hN hL hlarge hG
  intro m hm
  let r := (m : ℝ) / N
  have hN' : 0 < (N : ℝ) := by positivity
  have hL' : 0 < Real.log N := zero_lt_one.trans_le hL
  have hmin : (Real.log N) ^ ((h : ℝ) + ε) ≤ r := by
    unfold r
    rw [le_div_iff₀ hN', mul_comm]
    exact hm
  have hr : 1 < r := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (hlarge.trans hmin)
  have hr' : 0 < r := zero_lt_one.trans hr
  have hR : 1 ≤ Real.log r := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (hlarge.trans hmin)
  obtain ⟨hb, hcover, hP, hradix, hdepth, hloss⟩ := log_grid hN hL hr hR hδ
  let b := ⌈r ^ δ⌉₊
  let P := Nat.log b N + 1
  refine ⟨b, P, hb, hcover, ?_, ?_⟩
  · have hcount := log_absorb (h := h) (δ := δ) hε rfl hL' hr' hmin hG
    have hcard := log_point_budget hK hL' hr' hP hradix hdepth hcount
    have hi : (N : ℝ) * r = m := mul_div_cancel₀ _ hN'.ne'
    rw [hi] at hcard
    exact_mod_cast hcard
  · let Q := 1 + Real.log N / (1 + Real.log r)
    have hmain : (P : ℝ) + 1 ≤ K * Q := hloss
    unfold lossBudget
    calc
      _ ≤ 3 * (6 * (K * Q)) ^ h := by gcongr
      _ = 3 * (6 * K) ^ h * Q ^ h := by rw [← mul_assoc 6 K, mul_pow, mul_assoc]

/-- For every budget at least N times log(N)^(h+ε), the tensor construction
gives the claimed loss with a common constant and a common threshold. -/
theorem sampling_log_upper {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε)
    (ι : Type) [Fintype ι] (hd : Fintype.card ι = h + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      (N : ℝ) * (Real.log N) ^ ((h : ℝ) + ε) ≤ (m : ℝ) →
        ∃ W : Finset (ι → UnitAddCircle), W.card ≤ m ∧
          Norms N W (C * (1 + Real.log N / (1 + Real.log ((m : ℝ) / N))) ^ h) := by
  let δ := ε / (2 * ((h : ℝ) + ε) * ((h : ℝ) + 1))
  let K := 2 + 2 / δ
  have hh' : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hK : 0 < K := by unfold K δ; positivity
  refine ⟨3 * (6 * K) ^ h, by positivity, ?_⟩
  filter_upwards [upper_log_parameters (h := h) hε] with N hN
  intro m hm
  obtain ⟨b, P, hb, hcover, hcount, hloss⟩ := hN m hm
  obtain ⟨W, hcard, hW⟩ := tensor_design hb h ι hd P
  exact ⟨W, hcard.trans hcount, (hW.restrict hcover hloss).real⟩

end HyperbolicCross
