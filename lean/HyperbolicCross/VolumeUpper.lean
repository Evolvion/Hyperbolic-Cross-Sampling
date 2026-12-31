import HyperbolicCross.VolumeUpperTail

/-!
# The exceptional-volume law and its transition

A single pair of dimension-dependent constants works for all integer
bandwidths and all volumes strictly between zero and one. The lower
inequalities quantify over every valid control constant, so no convention
about infima or attainment is needed. Divergence beyond the transition
depends only on the unconditional one-axis example.
-/

open Filter Real
noncomputable section
namespace HyperbolicCross.Volume

variable {h N : ℕ} {C F G b B c : ℝ}

/-- The product and single-axis lower estimates on the standard `Fin` torus. -/
theorem lower (hh : 1 ≤ h) (hN : 2 ≤ N) (hb : 0 < b) (hb' : b < 1)
    (hctrl : Controls (Fin (h+1)) N b B) :
    profile h N b + exp (log 4 / 8 * N * (-log (1-b))) ≤ (2*(8*(h:ℝ)^2)^h+4)*B := by
  let e : Fin (h+1) ≃ Axes h := Fintype.equivOfCardEq (by simp [Axes])
  exact missing_lower hh hN hb hb' (hctrl.reindex e)

/-- Use the same small constant as the prefactor and in the exponential. -/
lemma lower_normalized (hh : 1 ≤ h) (hN : 2 ≤ N) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 < c) (hγ : c ≤ log 4 / 8) (hD : c ≤ 1/(2*(8*(h:ℝ)^2)^h+4))
    (hctrl : Controls (Fin (h+1)) N b B) :
    c * (profile h N b + exp (c*N*(-log (1-b)))) ≤ B := by
  have hβ := hb.trans_le (beta_ge hb')
  have he : exp (c*N*(-log (1-b))) ≤ exp (log 4 / 8 * N * (-log (1-b))) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hγ (by positivity)) hβ.le)
  have hB := zero_le_one.trans (hctrl.one_le (by omega) hb.le)
  calc
    _ ≤ c * ((2*(8*(h:ℝ)^2)^h+4)*B) := mul_le_mul_of_nonneg_left
      ((add_le_add_right he _).trans (lower hh hN hb hb' hctrl)) hc.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hB ((le_div_iff₀ (by positivity)).mp hD)

/-- Both sides of the global law, and the matching profile throughout the
range `b ≤ c J/N`. -/
def Law (h : ℕ) : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → b < 1 →
    (∀ B : ℝ, Controls (Fin (h+1)) N b B →
      c * (profile h N b + exp (c*N*(-log (1-b)))) ≤ B) ∧
    Controls (Fin (h+1)) N b (D*(profile h N b + exp (D*N*(-log (1-b))))) ∧
    (b ≤ c*width N/N →
      (∀ B : ℝ, Controls (Fin (h+1)) N b B → c*profile h N b ≤ B) ∧
      Controls (Fin (h+1)) N b (D*profile h N b))

/-- The parameter choices and normalization reduce the entire result to the
three analytic estimates. Their constants need not coincide. -/
theorem law_of_bounds (hh : 1 ≤ h) (hf : 1 ≤ F) (hg : 1 ≤ G) (hc : 1 ≤ C)
    (hshort : Short h F) (hcrude : Crude h G) (hloc : Local h C) : Law h := by
  obtain ⟨R,hr,hprofile⟩ := profile_upper hh hf hg hc hshort hcrude hloc
  obtain ⟨K,hk,hglobal⟩ := upper hh hf hg hc hshort hcrude hloc
  let c := min (transition h C) (min (log 4 / 8) (1/(2*(8*(h:ℝ)^2)^h+4)))
  have hp : 0 < c := lt_min (transition_pos h hc) (lt_min
    (div_pos (log_pos (by norm_num)) (by norm_num)) (by positivity))
  have hs : c ≤ transition h C := min_le_left _ _
  have hγ : c ≤ log 4 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hD : c ≤ 1/(2*(8*(h:ℝ)^2)^h+4) := (min_le_right _ _).trans (min_le_right _ _)
  let D := max R K
  have hd : 0 < D := hr.trans_le (le_max_left _ _)
  refine ⟨c,D,hp,hd,?_⟩
  intro N hN b hb hb'
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hphi := zero_le_one.trans (profile_one h N b)
  have hlo := fun B => lower_normalized (B := B) hh hN hb hb' hp hγ hD
  refine ⟨hlo,?_,?_⟩
  · refine (hglobal N hN b hb hb').raise ?_
    rw [mul_add, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hphi)
      (exp_raise (le_max_right _ _) hk.le (le_max_right _ _) hb hb' N)
  · intro hsmall
    have mass : (N:ℝ)*b ≤ transition h C * width N :=
      ((le_div_iff₀' hn).mp hsmall).trans (mul_le_mul_of_nonneg_right hs (width_pos N).le)
    constructor
    · intro B hB
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) hp.le).trans (hlo B hB)
    · exact (hprofile N hN b hb mass).raise (mul_le_mul_of_nonneg_right (le_max_left _ _) hphi)

/-- Once the normalized missing volume crosses a prescribed threshold, every
admissible constant exceeds the corresponding multiple of `H^h`. -/
theorem transition_lower (hN : 2 ≤ N) (hb : 0 < b) (hb' : b < 1)
    (hctrl : Controls (Fin (h+1)) N b B) (a : ℝ)
    (ha : ((h:ℝ) + 8*|a|)/(log 4 / 8) ≤ (N:ℝ)*b / width N) :
    a ≤ B/(height N)^h := by
  let γ := log 4 / 8
  have hp : 0 < γ := div_pos (log_pos (by norm_num)) (by norm_num)
  have hH := zero_lt_one.trans_le (height_one N)
  have hj : log (height N) ≤ width N :=
    log_le_log hH (le_add_of_nonneg_left zero_le_one)
  have hβ : b ≤ -log (1-b) := beta_ge hb'
  have hexp : (h:ℝ)*log (height N) + 4*|a| ≤ γ*N*(-log (1-b)) := by
    have hu := (div_le_div_iff₀ hp (width_pos N)).mp ha
    linarith only [hu, mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_left (width_half N) (abs_nonneg a),
      mul_le_mul_of_nonneg_left hβ (show 0 ≤ γ*N by positivity)]
  have he : exp (γ*N*(-log (1-b))) ≤ 4*B := by
    simpa only [one_div, log_inv] using hctrl.exponential_lower (by omega) hb hb'
  have hl : (height N)^h * (4*a) ≤ 4*B := by
    calc
      _ ≤ (height N)^h * exp (4*|a|) := mul_le_mul_of_nonneg_left
        (by linarith only [le_abs_self a, Real.add_one_le_exp (4*|a|)]) (by positivity)
      _ = exp ((h:ℝ)*log (height N) + 4*|a|) := by
        rw [exp_add, exp_nat_mul, exp_log hH]
      _ ≤ _ := (exp_le_exp.mpr hexp).trans he
  rw [le_div_iff₀' (by positivity)]
  linarith only [hl]

/-- If `Nb/J` tends to infinity, any valid sequence of losses divided by
`H^h` also tends to infinity. No upper estimate is used. -/
theorem transition_divergence {h : ℕ} {b B : ℕ → ℝ}
    (hb : ∀ᶠ N in atTop, 0 < b N ∧ b N < 1)
    (hctrl : ∀ᶠ N in atTop, Controls (Fin (h+1)) N (b N) (B N))
    (hlim : Tendsto (fun N : ℕ => (N:ℝ)*b N / width N) atTop atTop) :
    Tendsto (fun N => B N/(height N)^h) atTop atTop := by
  refine tendsto_atTop.2 (fun a => ?_)
  filter_upwards [eventually_ge_atTop (2:ℕ), hb, hctrl,
    hlim.eventually (eventually_ge_atTop (((h:ℝ)+8*|a|)/(log 4 / 8)))] with N hN h hbnd ha
  exact transition_lower hN h.1 h.2 hbnd a ha

end HyperbolicCross.Volume
