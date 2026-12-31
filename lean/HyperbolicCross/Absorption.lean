import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Real

/-!
# Closing the volume upper estimate

The two inputs are a local estimate for `U` and an estimate for the global
maximum `M`. Their constants and the dimension are fixed. The threshold on
the level is independent of the volume parameter `A` and of the two norms.
-/

namespace HyperbolicCross

/-- Replacing `log H` by `log (1+H)` costs less than one for `H ≥ 1`. -/
lemma absorption_log {H : ℝ} (hH : 1 ≤ H) : log (1+H) ≤ 1+log H := by
  have hp := zero_lt_one.trans_le hH
  have hh := log_le_log (by positivity : 0 < 1+H) (show 1+H ≤ 2*H by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hh
  linarith only [hh, log_two_lt_d9]

/-- The integer spacing keeps the power of two small and the number of
remaining levels comparable to `H / log(1+H)`. -/
lemma absorption_spacing {h L : ℕ} {H J : ℝ} (hH : H = 1 + (L:ℝ))
    (hJ : J = log (1+H)) (hlarge : 64*((h:ℝ)+1) ≤ log H) :
    let s := max 1 ⌊log H / (64*((h:ℝ)+1)*log 2)⌋₊
    (2:ℝ)^((h+1)*s) ≤ H^((1:ℝ)/64) ∧
      1+(L:ℝ)/s ≤ 257*((h:ℝ)+1)*(H/J) := by
  intro s
  let d := (h:ℝ)+1
  let x := log H / (64*d*log 2)
  have hd : 1 ≤ d := by unfold d; simp
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hH1 : 1 ≤ H := by rw [hH]; simp
  have hH0 : 0 < H := zero_lt_one.trans_le hH1
  have hJ0 : 0 < J := hJ.symm ▸ log_pos (by linarith : 1 < 1+H)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hlog' : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hden : 0 < 64*d*log 2 := by positivity
  have hx : 1 ≤ x := by
    refine (one_le_div hden).mpr (le_trans ?_ hlarge)
    exact mul_le_of_le_one_right (by positivity) hlog'
  have hs : s = ⌊x⌋₊ := max_eq_right (Nat.le_floor (by simpa only [Nat.cast_one] using hx))
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from le_max_left _ _)
  have hs0 : 0 < (s:ℝ) := zero_lt_one.trans_le hs1
  have hlow : (s:ℝ) ≤ x := by rw [hs]; exact Nat.floor_le (by linarith)
  have hhigh : x ≤ 2*(s:ℝ) := by
    have hu := Nat.lt_floor_add_one x
    rw [← hs] at hu
    linarith
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_rpow hH0]
    push_cast
    change d * (s:ℝ) * log 2 ≤ 1/64 * log H
    linarith only [(le_div_iff₀ hden).mp hlow]
  · have hJH : J ≤ H := by
      rw [hJ]
      linarith [log_le_sub_one_of_pos (show 0 < 1+H by positivity)]
    have hJlog : J ≤ 2*log H := by
      unfold d at hd
      linarith only [hJ, absorption_log hH1, hd, hlarge]
    have hJs : J ≤ 256*d*s := by
      have hu := (div_le_iff₀ hden).mp hhigh
      have hl := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ d*s by positivity)
      linarith only [hJlog, hu, hl]
    have hratio : (L:ℝ)/s ≤ 256*d*(H/J) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hs0 hJ0]
      calc
        (L:ℝ)*J ≤ H*(256*d*s) := mul_le_mul (by linarith only [hH]) hJs hJ0.le hH0.le
        _ = _ := by ring
    have hone : 1 ≤ d*(H/J) := one_le_mul_of_one_le_of_one_le hd ((one_le_div hJ0).mpr hJH)
    change 1 + (L:ℝ)/s ≤ 257*d*(H/J)
    linarith only [hratio, hone]

/-- The chosen cutoff and small-volume range turn the local estimate into a
gain of `H^(-3/32)` on both terms. -/
lemma absorption_local {h : ℕ} {H C A M U : ℝ} (hH : 1 ≤ H) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hA : A ≤ 1 + log (1+H) / (32*(C+1)))
    (hu : let lam := H^(-(1:ℝ)/2)
          U ≤ C * exp (C*A) * (lam^(-(5:ℝ)/8) * H^((h:ℝ)-1/2) + lam^((1:ℝ)/4) * M)) :
    U ≤ C * exp (C+1) * H^(-(3:ℝ)/32) * (H^h + M) := by
  have hp := zero_lt_one.trans_le hH
  have hc := zero_lt_one.trans_le hC
  have hj : 0 ≤ log (1+H) := log_nonneg (by linarith)
  have he : exp (C*A) ≤ exp (C+1) * H^((1:ℝ)/32) := by
    have hsmall : C*(log (1+H) / (32*(C+1))) ≤ log (1+H)/32 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 32*(C+1))]
      linarith only [hj]
    rw [rpow_def_of_pos hp, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hA hc.le, hsmall, absorption_log hH]
  have hfirst : (H^(-(1:ℝ)/2))^(-(5:ℝ)/8) * H^((h:ℝ)-1/2) ≤ H^(-(1:ℝ)/8) * H^h := by
    rw [← rpow_mul hp.le, ← rpow_add hp, ← rpow_natCast H h, ← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hH (by linarith)
  have hsecond : (H^(-(1:ℝ)/2))^((1:ℝ)/4) = H^(-(1:ℝ)/8) := by
    rw [← rpow_mul hp.le]
    norm_num
  dsimp only at hu
  rw [hsecond] at hu
  calc
    U ≤ C * (exp (C+1) * H^((1:ℝ)/32)) * (H^(-(1:ℝ)/8)*H^h + H^(-(1:ℝ)/8)*M) :=
      hu.trans (mul_le_mul (mul_le_mul_of_nonneg_left he hc.le)
        (add_le_add_left hfirst _) (by positivity) (by positivity))
    _ = C * exp (C+1) * (H^((1:ℝ)/32) * H^(-(1:ℝ)/8)) * (H^h + M) := by ring
    _ = _ := by rw [← rpow_add hp]; norm_num

/-- Multiplication by the three factors in the global estimate uses only
`1/16` of the exponent, leaving a gain of `1/32`. -/
lemma absorption_reduction {h L s : ℕ} {H J C A M U : ℝ} (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hU : 0 ≤ U)
    (ha : A ≤ H^((1:ℝ)/64)) (hs : (2:ℝ)^((h+1)*s) ≤ H^((1:ℝ)/64))
    (hr : 1+(L:ℝ)/s ≤ 257*((h:ℝ)+1)*(H/J))
    (hu : U ≤ C * exp (C+1) * H^(-(3:ℝ)/32) * (H^h + M))
    (hm : M ≤ C*(1+(L:ℝ)/s)^h +
      C*A*(2:ℝ)^((h+1)*s) * H^((h:ℝ)/(32*((h:ℝ)+1))) * U) :
    M ≤ C*(257*((h:ℝ)+1))^h * (H/J)^h +
      C^2 * exp (C+1) * H^(-(1:ℝ)/32) * (H^h + M) := by
  have hp := zero_lt_one.trans_le hH
  have hc := zero_lt_one.trans_le hC
  have hdiv : H^((h:ℝ)/(32*((h:ℝ)+1))) ≤ H^((1:ℝ)/32) := by
    refine rpow_le_rpow_of_exponent_le hH ?_
    rw [div_le_iff₀ (by positivity : 0 < 32*((h:ℝ)+1))]
    linarith
  have he : H^((1:ℝ)/64) * H^((1:ℝ)/64) * H^((1:ℝ)/32) * H^(-(3:ℝ)/32) =
      H^(-(1:ℝ)/32) := by
    rw [← rpow_add hp, ← rpow_add hp, ← rpow_add hp]
    norm_num
  apply hm.trans
  apply add_le_add
  · calc
      _ ≤ C*(257*((h:ℝ)+1)*(H/J))^h := by gcongr
      _ = _ := by rw [mul_pow (257*((h:ℝ)+1)), mul_assoc]
  · calc
      _ ≤ C*H^((1:ℝ)/64)*H^((1:ℝ)/64) * H^((1:ℝ)/32) *
          (C * exp (C+1) * H^(-(3:ℝ)/32) * (H^h + M)) := by gcongr
      _ = _ := by rw [← he]; ring

/-- Once a small power dominates the fixed coefficient and the logarithmic
loss, the right-hand side contains at most half the global maximum. -/
lemma absorption_close {h : ℕ} {H J F K M : ℝ} (hH : 0 < H) (hJ : 0 < J)
    (hM : 0 ≤ M) (hq : 2 ≤ H^((1:ℝ)/64))
    (hk : K ≤ H^((1:ℝ)/64)) (hj : J^h ≤ H^((1:ℝ)/64))
    (hm : M ≤ F*(H/J)^h + K*H^(-(1:ℝ)/32)*(H^h + M)) :
    M ≤ 2*(F+1)*(H/J)^h := by
  let q := H^((1:ℝ)/64)
  have hq0 : 0 < q := by unfold q; positivity
  have hgain : K*H^(-(1:ℝ)/32) ≤ q⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ H^(-(1:ℝ)/32))) ?_
    unfold q
    rw [← rpow_add hH, ← rpow_neg hH.le]
    norm_num
  have hbase : q⁻¹ * H^h ≤ (H/J)^h := by
    rw [inv_mul_le_iff₀ hq0]
    calc
      H^h = J^h * (H/J)^h := by rw [← mul_pow, mul_div_cancel₀ _ hJ.ne']
      _ ≤ q * (H/J)^h := mul_le_mul_of_nonneg_right hj (by positivity)
  have hhalf : q⁻¹ * M ≤ M/2 := by
    rw [inv_mul_le_iff₀ hq0]
    change 2 ≤ q at hq
    linarith only [mul_le_mul_of_nonneg_right hq hM]
  have hcost : K*H^(-(1:ℝ)/32)*(H^h+M) ≤ q⁻¹ * (H^h+M) :=
    mul_le_mul_of_nonneg_right hgain (by positivity)
  linarith only [hm, hcost, hbase, hhalf]

/-- The same level threshold works for every allowed value of `A`. -/
lemma absorption_growth {h : ℕ} (hh : 1 ≤ h) (K : ℝ) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧ 64*((h:ℝ)+1) ≤ log H ∧
      2 ≤ H^((1:ℝ)/64) ∧ K ≤ H^((1:ℝ)/64) ∧
      1+log (1+H) ≤ H^((1:ℝ)/64) ∧ (log (1+H))^h ≤ H^((1:ℝ)/64) := by
  let r := 1/(64*(h:ℝ))
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ (1:ℝ)/64 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht := tendsto_rpow_atTop (show 0 < (1:ℝ)/64 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (64*((h:ℝ)+1))),
    ht.eventually (eventually_ge_atTop 2), ht.eventually (eventually_ge_atTop K),
    (isLittleO_log_rpow_atTop hr).bound (show 0 < (1:ℝ)/3 by norm_num)]
    with H hH hlog hq hk hsmall
  have hp := zero_lt_one.trans_le hH
  have hlog0 : 0 ≤ log H := log_nonneg hH
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg (by positivity)] at hsmall
  have hj : 1+log (1+H) ≤ H^r := by
    linarith only [hsmall, absorption_log hH, hlog, hh']
  refine ⟨hH, hlog, hq, hk, hj.trans (rpow_le_rpow_of_exponent_le hH hs), ?_⟩
  have hj0 : 0 ≤ log (1+H) := log_nonneg (by linarith)
  calc
    (log (1+H))^h ≤ (H^r)^h := pow_le_pow_left₀ hj0 (by linarith only [hj]) h
    _ = _ := by
      rw [← rpow_mul_natCast hp.le]
      have hmul : r * h = (1:ℝ)/64 := by
        have hne : (h:ℝ) ≠ 0 := by positivity
        unfold r
        field_simp
      rw [hmul]

/-- Conditional closing estimate for the long-range volume argument. The
hypotheses are the local and global norm inequalities at the indicated cutoff
and step. The volume parameter can vary throughout the stated interval. -/
theorem volume_absorption {h : ℕ} {C : ℝ} (hh : 1 ≤ h) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L : ℕ in atTop,
      let H := 1 + (L:ℝ)
      let J := log (1+H)
      let d := h + 1
      let p := 32*(d:ℝ)
      let s := max 1 ⌊log H / (64*(d:ℝ)*log 2)⌋₊
      let lam := H^(-(1:ℝ)/2)
      ∀ A M U : ℝ, A ≤ 1 + J / (32*(C+1)) → 0 ≤ M → 0 ≤ U →
        U ≤ C * exp (C*A) * (lam^(-(5:ℝ)/8) * H^((h:ℝ)-1/2) + lam^((1:ℝ)/4) * M) →
        M ≤ C*(1+(L:ℝ)/s)^h + C*A*(2:ℝ)^(d*s) * H^((h:ℝ)/p) * U →
        M ≤ D*(H/J)^h := by
  let F := C*(257*((h:ℝ)+1))^h
  let K := C^2 * exp (C+1)
  have hc := zero_lt_one.trans_le hC
  refine ⟨2*(F+1), by unfold F; positivity, ?_⟩
  have ht : Tendsto (fun L : ℕ => 1 + (L:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (absorption_growth hh K)] with L hg
  intro H J d p s lam A M U hA hM hU hu hm
  obtain ⟨hH, hlarge, hq, hk, ha, hj⟩ := hg
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hJ : 0 < J := log_pos (by linarith : 1 < 1+H)
  have hs : A ≤ H^((1:ℝ)/64) := hA.trans ((add_le_add_right
    (div_le_self hJ.le (show 1 ≤ 32*(C+1) by linarith)) 1).trans ha)
  have hlocal := absorption_local (h := h) hH hC hM hA hu
  obtain ⟨hpow, hratio⟩ := absorption_spacing (L := L) (H := H) (J := J) rfl rfl hlarge
  unfold p s d at hm
  simp only [Nat.cast_add, Nat.cast_one] at hm
  have hglobal := absorption_reduction hH hC hU hs hpow hratio hlocal hm
  exact absorption_close hp hJ hM hq hk hj hglobal

end HyperbolicCross
