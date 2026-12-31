import HyperbolicCross.MissingLower
import HyperbolicCross.Upper

/-!
# Matched estimates at a fixed power and two boundedness criteria

Quantification over actual sample sets avoids conventions about an infimum of
an empty set. All constants are uniform in the exponent, while the starting
bandwidth may depend on it.
-/

open Filter
noncomputable section
namespace HyperbolicCross

variable {h N : ℕ} {η δ B : ℝ}

/-- The slack between two exponents pays for strict avoidance of a set. -/
theorem mass_times_budget {m : ℕ} (hn : 2 ≤ N) (hlt : η < δ)
    (hm : (m:ℝ) ≤ (N:ℝ)^(1+η)) : (N:ℝ)^(-(1+δ)) * m < 1 := by
  have hn' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, div_lt_one (by positivity)]
  exact hm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith))

/-- Constants are in every nonzero cross. -/
theorem one_mem {ι : Type} [Fintype ι] (hn : 1 ≤ N) :
    (fun _ : ι → UnitAddCircle => ((1:ℝ) : ℂ)) ∈ crossSpace ι N := by
  apply Submodule.subset_span
  refine ⟨0, by simpa using hn, ?_⟩
  funext x
  simp [UnitAddTorus.mFourier, fourier_apply]

theorem Norms.nonempty {ι : Type} [Fintype ι] {W : Finset (ι → UnitAddCircle)}
    (hW : Norms N W B) (hn : 1 ≤ N) : W.Nonempty := by
  by_contra he
  have he' := Finset.not_nonempty_iff_eq_empty.mp he
  have H := hW (fun _ => 1) (one_mem hn) 0 le_rfl (by simp [he']) 0
  norm_num at H

theorem Norms.one_le {ι : Type} [Fintype ι] {W : Finset (ι → UnitAddCircle)}
    (hW : Norms N W B) (hn : 1 ≤ N) : 1 ≤ B := by
  simpa using hW (fun _ => 1) (one_mem hn) 1 zero_le_one (by simp) 0

/-- The lower estimate is a statement about *every* sampling set.
The upper estimate supplies a nonempty one within the integer budget. -/
theorem sampling_law (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop,
      (∀ W : Finset (Axes h → UnitAddCircle), W.card ≤ ⌊(N:ℝ)^(1+η)⌋₊ →
        ∀ B : ℝ, Norms N W B → (η⁻¹)^h ≤ 2*(4*(h:ℝ))^h*B) ∧
      (∃ W : Finset (Axes h → UnitAddCircle), W.Nonempty ∧ W.card ≤ ⌊(N:ℝ)^(1+η)⌋₊ ∧
        Norms N W (3*(12*((h:ℝ)+1))^h*(η⁻¹)^h)) := by
  filter_upwards [eventually_ge_atTop (2:ℕ), missing_power_linear hh (show 0 < 2*η by positivity),
    sampling_power_upper hh hη hη1 (Axes h) (by simp [Axes])] with N hn hl hu
  constructor
  · intro W hw B hW
    have mass := mass_times_budget hn (by linarith : η < 2*η)
      (Nat.le_floor_iff (by positivity) |>.mp hw)
    have hlow := hl B (hW.controls mass)
    have he : η⁻¹ = 2*(2*η)⁻¹ := by field_simp
    calc
      _ = 2^h * ((2*η)⁻¹)^h := by rw [he, mul_pow]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (2:ℝ)^h)).trans_eq (by
        rw [show (4:ℝ)*h = 2*(2*h) by ring, mul_pow (2:ℝ) (2*h:ℝ)]
        ring)
  · obtain ⟨W, hw, hW⟩ := hu
    exact ⟨W, hW.nonempty (by omega), Nat.le_floor hw, hW⟩

/-- The sharp power for missing mass, without the longer volume proof. -/
theorem missing_law (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop,
      (∀ B : ℝ, Controls (Axes h) N ((N:ℝ)^(-(1+η))) B →
        (η⁻¹)^h ≤ 2*(2*(h:ℝ))^h*B) ∧
      Controls (Axes h) N ((N:ℝ)^(-(1+η))) (3*(24*((h:ℝ)+1))^h*(η⁻¹)^h) := by
  filter_upwards [eventually_ge_atTop (2:ℕ), missing_power_linear hh hη,
    sampling_power_upper hh (half_pos hη) (by linarith) (Axes h) (by simp [Axes])] with N hn hl hu
  obtain ⟨W, hw, hW⟩ := hu
  refine ⟨hl, ?_⟩
  have he : 3*(12*((h:ℝ)+1))^h*((η/2)⁻¹)^h = 3*(24*((h:ℝ)+1))^h*(η⁻¹)^h := by
    rw [mul_assoc, ← mul_pow, mul_assoc 3, ← mul_pow, inv_div]
    congr 2
    rw [div_eq_mul_inv]
    ring
  rw [← he]
  exact hW.controls (mass_times_budget hn (by linarith) hw)

/-- A fixed power saving in the missing mass characterizes uniformly bounded loss. -/
theorem bounded_loss_iff {b : ℕ → ℝ} (hh : 1 ≤ h) :
    (∃ B : ℝ, ∀ᶠ N : ℕ in atTop, Controls (Axes h) N (b N) B) ↔
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, b N ≤ (N:ℝ)^(-(1+η)) := by
  constructor
  · rintro ⟨B, hc⟩
    exact bounded_loss_necessary hh hc
  · rintro ⟨η, hη, hη1, he⟩
    refine ⟨3*(24*((h:ℝ)+1))^h*(η⁻¹)^h, ?_⟩
    filter_upwards [missing_law hh hη hη1, he] with N hN hmass
    intro f hf E hE he
    exact hN.2 f hf E hE (he.trans hmass)

/-- Likewise a fixed power of oversampling is necessary and sufficient. -/
theorem bounded_sampling_iff {m : ℕ → ℕ} (hh : 1 ≤ h) :
    (∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∃ W : Finset (Axes h → UnitAddCircle),
      W.card ≤ m N ∧ Norms N W B) ↔
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1+η) ≤ m N := by
  constructor
  · rintro ⟨B, hc⟩
    let D := 2*(4*(h:ℝ))^h*B
    let η := (|D|+1)⁻¹
    have hp : 1 ≤ |D|+1 := by linarith [abs_nonneg D]
    have hη : 0 < η := by unfold η; positivity
    have hη1 : η ≤ 1 := (inv_le_iff_one_le_mul₀ (by positivity : 0 < |D|+1)).mpr
      (by rw [one_mul]; exact hp)
    refine ⟨η, hη, hη1, ?_⟩
    filter_upwards [hc, sampling_law hh hη hη1] with N hc hl
    obtain ⟨W, hw, hW⟩ := hc
    by_contra! hbad
    have hlow : (η⁻¹)^h ≤ D := hl.1 W (hw.trans (Nat.le_floor hbad.le)) B hW
    have hex : D < (η⁻¹)^h := by
      unfold η
      rw [inv_inv]
      exact lt_of_lt_of_le (by linarith [le_abs_self D]) (le_self_pow₀ hp (by omega))
    exact hex.not_ge hlow
  · rintro ⟨η, hη, hη1, he⟩
    refine ⟨3*(12*((h:ℝ)+1))^h*(η⁻¹)^h, ?_⟩
    filter_upwards [sampling_power_upper hh hη hη1 (Axes h) (by simp [Axes]), he] with N hN hm
    obtain ⟨W, hw, hW⟩ := hN
    exact ⟨W, Nat.cast_le.mp (hw.trans hm), hW⟩

end HyperbolicCross
