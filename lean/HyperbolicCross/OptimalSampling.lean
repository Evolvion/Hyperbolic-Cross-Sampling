import HyperbolicCross.OptimalLoss
import HyperbolicCross.Main

/-!
# Sampling estimates at the infimum

A strict increase in the loss recovers a feasible design. This is only
needed for the boundedness criterion, and has no effect on the sharp
estimates for the infimum itself.
-/

open Filter Real HyperbolicCross.Recovery

noncomputable section

namespace HyperbolicCross.Optimal

variable {h N m : ℕ} {κ : ℝ}

/-- The sampling lower estimate includes the infinite-loss case. -/
theorem sampling_lower (hh : 1 ≤ h) (hN : 2 ≤ N) (hm : N ≤ m) :
    ENNReal.ofReal (rate h N m / (2 * (43 * (h : ℝ)^2)^h)) ≤ normingLoss (Axes h) N m := by
  apply le_norming
  rintro B ⟨W, hw, hW⟩
  have hp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [div_le_iff₀' (by positivity)]
  exact HyperbolicCross.sampling_lower hh hN hm hw hW.real

/-- The upper threshold is uniform over all qualifying sample budgets. -/
theorem sampling_upper (hh : 1 ≤ h) (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      (N : ℝ) * (log N) ^ ((h : ℝ) + κ) ≤ (m : ℝ) →
        normingLoss (Axes h) N m ≤ ENNReal.ofReal (C * rate h N m) := by
  obtain ⟨C, hC, hu⟩ := HyperbolicCross.sampling_upper hh hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), hu] with N hn hU
  intro m hm
  obtain ⟨W, _, hw, hW⟩ := hU m hm
  exact norming_le hn ⟨W, hw, hW.complex⟩

/-- Bounded optimal loss is equivalent to a fixed power of oversampling. -/
theorem bounded_sampling_iff {m : ℕ → ℕ} (hh : 1 ≤ h) :
    (∃ B : ℝ, ∀ᶠ N : ℕ in atTop, normingLoss (Axes h) N (m N) ≤ ENNReal.ofReal B) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 + η) ≤ m N := by
  constructor
  · rintro ⟨B, hb⟩
    suffices hex : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 + η) ≤ m N by
      obtain ⟨η, hp, _, hη⟩ := hex
      exact ⟨η, hp, hη⟩
    apply (HyperbolicCross.bounded_sampling_iff hh).mp
    refine ⟨|B| + 1, ?_⟩
    filter_upwards [hb] with N hN
    have hl : ENNReal.ofReal B < ENNReal.ofReal (|B| + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_abs_self B])
    obtain ⟨W, hw, hW⟩ := design_above (hN.trans_lt hl)
    exact ⟨W, hw, hW.real⟩
  · rintro ⟨η, hp, hη⟩
    have hcap : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 + min η 1) ≤ m N := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hη] with N hn hN
      exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (add_le_add_right (min_le_left _ _) _)).trans hN
    obtain ⟨B, hb⟩ := (HyperbolicCross.bounded_sampling_iff hh).mpr
      ⟨min η 1, lt_min hp zero_lt_one, min_le_right _ _, hcap⟩
    refine ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hb] with N hn hN
    obtain ⟨W, hw, hW⟩ := hN
    exact norming_le hn ⟨W, hw, hW.complex⟩

end HyperbolicCross.Optimal
