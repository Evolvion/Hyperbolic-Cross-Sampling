import HyperbolicCross.Main
import HyperbolicCross.Dimension
import HyperbolicCross.OptimalLoss

/-!
# From a missing set back to an injective sample map

The lower dimension count controls the extra log-log term in the denominator
of the volume profile. Evaluating that profile at b = 1/(2m) therefore gives
the sampling lower bound without invoking the direct sampling witnesses.
-/

open Filter Real
noncomputable section
namespace HyperbolicCross

variable {h N m : ℕ} {B η D : ℝ} {W : Finset (Axes h → UnitAddCircle)}

private theorem dyadic_comparison (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ 2 * log N ∧ log N ≤ 2 * (Nat.log 2 N : ℝ) := by
  obtain ⟨hl, _, hu⟩ := Moments.dyadic_level (show 1 ≤ N by omega)
  have he : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast hl
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hh
  have ht : 1 ≤ (Nat.log 2 N : ℝ) := by
    exact_mod_cast Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by simpa using hN : 2^1 ≤ N)
  constructor
  · have := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
    linarith
  · linarith

private theorem bandwidth_injective (hi : Function.Injective (Energy.sampleMap N W))
    (hw : W.card ≤ m) : N ≤ m :=
  (Energy.bandwidth_le_card h N).trans ((Energy.spectrum_card_of_injective hi).trans hw)

/-- The dimension estimate makes the extra logarithmic denominator
affordable for every injective sampling budget. -/
theorem width_of_injective (hh : 1 ≤ h) (hN : 2 ≤ N)
    (hi : Function.Injective (Energy.sampleMap N W)) (hw : W.card ≤ m) :
    log (2 + (Nat.log 2 N : ℝ)) ≤
      (1 + log (2 * dimensionFactor h)) * (1 + log ((m:ℝ)/N)) := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hr := (one_le_div hn0).mpr (by exact_mod_cast bandwidth_injective hi hw :
    (N:ℝ) ≤ m)
  have hd : 1 ≤ 2 * dimensionFactor h := by linarith [dimensionFactor_one h]
  have hlog := Real.log_pos hn
  have hpow : 1 + log N ≤ (1 + log N)^h :=
    le_self_pow₀ (by linarith) (by omega)
  have hm : (1 + log N)^h ≤ dimensionFactor h * ((m:ℝ)/N) := by
    rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm]
    exact dimension_of_injective (by omega) hi hw
  have hl := (dyadic_comparison hN).1
  have he : 2 + (Nat.log 2 N:ℝ) ≤ 2 * dimensionFactor h * ((m:ℝ)/N) := by
    rw [mul_assoc]
    linarith
  have hw' := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by linarith) (by linarith)] at hw'
  nlinarith [mul_nonneg (Real.log_nonneg hd) (Real.log_nonneg hr)]

/-- Explicit comparison factor before taking the h-th power. -/
def transferFactor (h : ℕ) := 2 * (2 + log (2 * dimensionFactor h))

theorem transferFactor_one (h : ℕ) : 1 ≤ transferFactor h := by
  unfold transferFactor
  linarith [Real.log_nonneg (by linarith [dimensionFactor_one h] : 1 ≤ 2 * dimensionFactor h)]


/-- The comparison needs injectivity but no numerical interpolation bound. -/
theorem rate_le_profile_of_injective (hh : 1 ≤ h) (hN : 2 ≤ N)
    (hi : Function.Injective (Energy.sampleMap N W)) (hw : W.card ≤ m) :
    rate h N m ≤ (transferFactor h)^h * profile h N (1/(2*(m:ℝ))) := by
  let L : ℝ := Nat.log 2 N
  let R := (m:ℝ)/N
  let J := log (2+L)
  let u := max 0 (log (1/((N:ℝ)*(1/(2*(m:ℝ))))))
  let D := 2 + log (2 * dimensionFactor h)
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hr : 1 ≤ R := (one_le_div hn0).mpr
    (by exact_mod_cast bandwidth_injective hi hw : (N:ℝ) ≤ m)
  have hL : 0 ≤ L := by unfold L; positivity
  have hJ : 0 < J := Real.log_pos (by linarith)
  have hlog := Real.log_nonneg hr
  have hu : u ≤ 1 + log R := by
    have he : 1/((N:ℝ)*(1/(2*(m:ℝ)))) = 2*R := by unfold R; field_simp
    unfold u
    rw [he, Real.log_mul (by norm_num) (by linarith)]
    exact max_le (by linarith) (by linarith [Real.log_two_lt_d9])
  have hj : J + u ≤ D * (1 + log R) := by
    have hh' : J ≤ (1 + log (2 * dimensionFactor h)) * (1 + log R) :=
      width_of_injective hh hN hi hw
    unfold D
    linarith
  have hju : 0 < J + u := add_pos_of_pos_of_nonneg hJ (le_max_left _ _)
  have ht : 0 < 1 + log R := by linarith
  have hq : log N / (1 + log R) ≤ transferFactor h * (L / (J + u)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht hju]
    have hn' : log N ≤ 2 * L := (dyadic_comparison hN).2
    exact (mul_le_mul hn' hj hju.le (by positivity)).trans_eq (by
      unfold transferFactor D
      ring)
  unfold rate profile
  rw [← mul_pow]
  have hl := Real.log_pos hn
  change (1 + log N / (1 + log R)) ^ h ≤ (transferFactor h * (1 + L/(J+u))) ^ h
  rw [mul_add, mul_one]
  exact pow_le_pow_left₀ (by positivity) (add_le_add (transferFactor_one h) hq) h

/-- An independent route from the volume theorem to the sampling lower
bound, using the strict translation budget at mass 1/(2m). -/
theorem Norms.lower_via_volume (hW : Norms N W B) (hh : 1 ≤ h) (hN : 2 ≤ N)
    (hw : W.card ≤ m) :
    rate h N m ≤ (transferFactor h)^h * (2*(8*(h:ℝ)^2)^h+4) * B := by
  have hm : 2 ≤ (m:ℝ) := by
    exact_mod_cast hN.trans (hW.bandwidth_le_card.trans hw)
  have hpos : 0 < 2*(m:ℝ) := by linarith
  have hb : 0 < 1/(2*(m:ℝ)) := by positivity
  have hb1 : 1/(2*(m:ℝ)) < 1 := (div_lt_one hpos).mpr (by linarith)
  have hbudget : 1/(2*(m:ℝ)) * W.card < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]
    have hw' : (W.card:ℝ) ≤ m := by exact_mod_cast hw
    linarith
  have hv := missing_lower hh hN hb hb1 (hW.controls hbudget)
  have ht := transferFactor_one h
  refine (rate_le_profile_of_injective hh hN hW.complex.injective hw).trans ?_
  rw [mul_assoc ((transferFactor h)^h)]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (Real.exp_pos _).le).trans hv)
    (by positivity)

/-- The converse survives optimization over point sets. An empty set of
feasible designs contributes an infinite loss, so no budget hypothesis is needed. -/
theorem Optimal.lower_via_volume (hh : 1 ≤ h) (hN : 2 ≤ N) (m : ℕ) :
    ENNReal.ofReal (rate h N m /
      ((transferFactor h)^h * (2*(8*(h:ℝ)^2)^h+4))) ≤
        Recovery.normingLoss (Axes h) N m := by
  apply Optimal.le_norming
  rintro B ⟨W, hw, hW⟩
  have ht := transferFactor_one h
  exact (div_le_iff₀' (by positivity)).mpr (hW.real.lower_via_volume hh hN hw)


/-- For each fixed power the extra log-log term is eventually small. -/
theorem width_small_at_power (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, log (2 + (Nat.log 2 N:ℝ)) ≤ η * log N := by
  have ht : Tendsto (fun N : ℕ ↦ log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := ht.const_mul_atTop (by norm_num : (0:ℝ) < 4)
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound
    (by positivity : 0 < η/4)
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (eventually_ge_atTop 1),
    ht'.eventually he] with N hn hl hs
  have hx : 1 ≤ 4 * log N := by linarith
  have hm : 2 + (Nat.log 2 N:ℝ) ≤ 4 * log N := by linarith [(dyadic_comparison hn).1]
  refine (Real.log_le_log (by positivity) hm).trans ?_
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
    abs_of_nonneg (zero_le_one.trans hx)] at hs
  linarith

/-- At power-law volume, the profile is comparable to η⁻ʰ as soon as the
extra log-log term is at most η log N. -/
theorem profile_power_bounds (h : ℕ) (hN : 2 ≤ N) (hη : 0 < η) (hη1 : η ≤ 1)
    (hj : log (2 + (Nat.log 2 N:ℝ)) ≤ η * log N) :
    (η⁻¹)^h ≤ 4^h * profile h N ((N:ℝ)^(-(1+η))) ∧
      profile h N ((N:ℝ)^(-(1+η))) ≤ 3^h * (η⁻¹)^h := by
  let L : ℝ := Nat.log 2 N
  let J := log (2 + L)
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hl := Real.log_pos hn
  have hL : 0 ≤ L := by unfold L; positivity
  have hJ : 0 < J := Real.log_pos (by linarith)
  have hw : 0 < J + η*log N := by positivity
  have he : max 0 (log (1/((N:ℝ)*(N:ℝ)^(-(1+η))))) = η * log N := by
    rw [one_div, Real.log_inv, Real.log_mul hn0.ne' (by positivity), Real.log_rpow hn0,
      show -(log N + -(1+η)*log N) = η * log N by ring, max_eq_right (by positivity)]
  have hu : L ≤ 2 * log N := (dyadic_comparison hN).1
  have hd : log N ≤ 2 * L := (dyadic_comparison hN).2
  have hs : J ≤ η * log N := hj
  have hlow : η⁻¹ ≤ 4 * (L / (J+η*log N)) := by
    rw [← one_div, ← mul_div_assoc, div_le_div_iff₀ hη hw]
    linarith [mul_le_mul_of_nonneg_left hd hη.le]
  have hhigh : L / (J+η*log N) ≤ 2 * η⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hw hη]
    linarith [mul_le_mul_of_nonneg_left hu hη.le]
  have hi : 1 ≤ η⁻¹ := one_le_inv₀ hη |>.mpr hη1
  unfold profile
  rw [he, ← mul_pow, ← mul_pow]
  constructor
  · exact pow_le_pow_left₀ (by positivity)
      (hlow.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))) h
  · change (1 + L / (J+η*log N)) ^ h ≤ (3 * η⁻¹) ^ h
    exact pow_le_pow_left₀ (by positivity) (by linarith) h

end HyperbolicCross
