import HyperbolicCross.Lower

/-!
For exceptional sets of mass `N^(-(1+η))`, fix the grid size and let its spacing
grow with the dyadic level. This gives a discrete obstruction for every integer
`K` satisfying `2hKη < 1`, including `K = 0`.
-/

open Filter

namespace HyperbolicCross

/-- A fixed number of extra bits covers the grid cardinality and overlap factor. -/
lemma missing_mass {h K N L t c : ℕ} {η : ℝ} (hη : 0 < η) (hn : 0 < N)
    (hu : N < 2^(L+h+2)) (hc : ((K:ℝ)+1)^h * 5^h ≤ 2^c)
    (ht : (L+h+2:ℕ) * η + (h:ℝ)+2+c ≤ t) :
    ((K:ℝ)+1)^h * (((2:ℝ)^L)⁻¹ * (5^h * ((2:ℝ)^t)⁻¹)) ≤ (N:ℝ)^(-(1+η)) := by
  have hn' : (N:ℝ) ≤ (2:ℝ)^(L+h+2) := by exact_mod_cast hu.le
  have he : (c:ℝ) + ((L+h+2:ℕ):ℝ)*(1+η) ≤ ((L+t:ℕ):ℝ) := by
    push_cast at ht ⊢
    linarith only [ht]
  have hpow : ((K:ℝ)+1)^h * 5^h * (N:ℝ)^(1+η) ≤ (2:ℝ)^(L+t) := by
    calc
      _ ≤ (2:ℝ)^c * ((2:ℝ)^(L+h+2))^(1+η) := mul_le_mul hc
        (Real.rpow_le_rpow (by positivity) hn' (by positivity)) (by positivity) (by positivity)
      _ = (2:ℝ)^((c:ℝ) + ((L+h+2:ℕ):ℝ)*(1+η)) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
          Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ (2:ℝ)^(L+t) := by
        rw [← Real.rpow_natCast 2 (L+t)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  rw [Real.rpow_neg (by positivity), ← mul_le_mul_iff_left₀
    (by positivity : 0 < (N:ℝ)^(1+η)), inv_mul_cancel₀ (by positivity)]
  calc
    _ = ((K:ℝ)+1)^h * 5^h * (N:ℝ)^(1+η) * ((2:ℝ)^(L+t))⁻¹ := by
      rw [pow_add, mul_inv]
      ring
    _ ≤ 1 := mul_inv_le_one_of_le₀ hpow (by positivity)

/-- For fixed grid size, the available level eventually exceeds the spacing
cost whenever the coefficient of `L` in that cost is strictly below one. -/
theorem missing_grid_lower {h K : ℕ} {η : ℝ} (hη : 0 < η)
    (hsmall : 2*(h:ℝ)*K*η < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, Controls (Axes h) N ((N:ℝ)^(-(1+η))) B →
      ((K:ℝ)+1)^h ≤ 2*B := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (((K:ℝ)+1)^h * 5^h) (by norm_num : (1:ℝ) < 2)
  let u := 2*(h:ℝ)*K
  let A := u * (((h:ℝ)+2)*η + (h:ℝ)+3+c) / (1-u*η)
  have hden : 0 < 1-u*η := sub_pos.mpr hsmall
  filter_upwards [eventually_ge_atTop (2^(2*(h+1))),
    eventually_ge_atTop (2^(⌈A⌉₊+h+1))] with N hN hlarge
  intro B hC
  let L := Nat.log 2 N - (h+1)
  let t := ⌈((L+h+2:ℕ):ℝ)*η⌉₊ + h+2+c
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨hl,hu,_⟩ := level_choice hN
  have ht : 1 ≤ t := by unfold t; omega
  have hL : 2*t*h*K ≤ L := by
    have hcut : ⌈A⌉₊ ≤ L := by
      have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge
      unfold L
      omega
    have hcut' := (div_le_iff₀ hden).mp (Nat.ceil_le.mp hcut : A ≤ (L:ℝ))
    have ht' : (t:ℝ) ≤ ((L:ℝ)+h+2)*η + (h:ℝ)+3+c := by
      have hh := Nat.ceil_lt_add_one
        (show 0 ≤ ((L+h+2:ℕ):ℝ)*η by positivity)
      unfold t
      push_cast at hh ⊢
      linarith only [hh]
    have hbudget : u * (t:ℝ) ≤ (L:ℝ) := by
      have hu0 : 0 ≤ u := by unfold u; positivity
      linarith only [mul_le_mul_of_nonneg_left ht' hu0, hcut']
    have hreal : 2*(t:ℝ)*h*K ≤ (L:ℝ) := by
      unfold u at hbudget
      linarith only [hbudget]
    exact_mod_cast hreal
  refine hC.finite_bound ht hL hl (missing_mass hη hn hu hc.le ?_)
  have hceil := Nat.le_ceil (((L+h+2:ℕ):ℝ)*η)
  unfold t
  push_cast at hceil ⊢
  linarith only [hceil]

/-- The ceiling of `1/(2hη)` is an admissible number of grid positions per axis. -/
theorem missing_power_linear {h : ℕ} {η : ℝ} (hh : 1 ≤ h) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, Controls (Axes h) N ((N:ℝ)^(-(1+η))) B →
      (η⁻¹)^h ≤ 2*(2*(h:ℝ))^h*B := by
  let r := η⁻¹ / (2*(h:ℝ))
  let K := ⌈r⌉₊ - 1
  have hp : 0 < 2*(h:ℝ) := by positivity
  have hr : 0 < r := by unfold r; positivity
  have hk : K+1 = ⌈r⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr hr)
  have hlo : (K:ℝ) < r := Nat.lt_ceil.mp (by omega)
  have hhi : r ≤ (K:ℝ)+1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, hk]
    exact Nat.le_ceil _
  have hs : 2*(h:ℝ)*K*η < 1 := by
    have hu := mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mp hlo) hη
    rw [inv_mul_cancel₀ hη.ne'] at hu
    linarith only [hu]
  filter_upwards [missing_grid_lower hη hs] with N hgrid
  intro B hC
  have hcomp : η⁻¹ ≤ 2*(h:ℝ)*((K:ℝ)+1) := by
    rw [mul_comm (2*(h:ℝ))]
    exact (div_le_iff₀ hp).mp hhi
  calc
    (η⁻¹)^h ≤ (2*(h:ℝ)*((K:ℝ)+1))^h := pow_le_pow_left₀ (by positivity) hcomp _
    _ = (2*(h:ℝ))^h * ((K:ℝ)+1)^h := mul_pow _ _ _
    _ ≤ (2*(h:ℝ))^h * (2*B) := mul_le_mul_of_nonneg_left (hgrid B hC) (by positivity)
    _ = _ := by ring

/-- Power lower bound in the same dimension convention as the sampling bound. -/
theorem missing_power_lower {h : ℕ} {η : ℝ} (hh : 1 ≤ h) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, Controls (Axes h) N ((N:ℝ)^(-(1+η))) B →
      (η⁻¹)^h ≤ 2*(2*(h:ℝ)^2)^h*B := by
  filter_upwards [missing_power_linear hh hη] with N hlin
  intro B hC
  have hc := hlin B hC
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (η⁻¹)^h by positivity).trans hc) (by positivity)
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hbase : 2*(h:ℝ) ≤ 2*(h:ℝ)^2 := by nlinarith
  exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hbase h) (by positivity)) hb)

/-- A uniform loss bound forces a fixed positive power saving over mass `1/N`. -/
theorem bounded_loss_necessary {h : ℕ} {b : ℕ → ℝ} {B : ℝ} (hh : 1 ≤ h)
    (hC : ∀ᶠ N : ℕ in atTop, Controls (Axes h) N (b N) B) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, b N ≤ (N:ℝ)^(-(1+η)) := by
  let D := 2*(2*(h:ℝ))^h*B
  let η := (|D|+1)⁻¹
  have hp : 1 ≤ |D|+1 := by linarith [abs_nonneg D]
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1 := (inv_le_iff_one_le_mul₀ (by positivity : 0 < |D|+1)).mpr
    (by rw [one_mul]; exact hp)
  refine ⟨η, hη, hη1, ?_⟩
  filter_upwards [hC, missing_power_linear hh hη] with N hc hl
  by_contra! hbad
  have hc' : Controls (Axes h) N ((N:ℝ)^(-(1+η))) B :=
    fun f hf E hE he => hc f hf E hE (he.trans hbad.le)
  have hlow : (η⁻¹)^h ≤ D := hl B hc'
  have hex : D < (η⁻¹)^h := by
    unfold η
    rw [inv_inv]
    exact lt_of_lt_of_le (by linarith [le_abs_self D]) (le_self_pow₀ hp (by omega))
  exact hex.not_ge hlow

end HyperbolicCross
