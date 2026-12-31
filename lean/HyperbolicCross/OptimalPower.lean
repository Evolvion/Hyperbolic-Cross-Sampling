import HyperbolicCross.OptimalSampling
import HyperbolicCross.Power

/-!
# Power laws and the boundedness criterion for optimal exceptional-set loss
-/

open Filter Real HyperbolicCross.Recovery

noncomputable section

namespace HyperbolicCross.Optimal

variable {h : ℕ} {η : ℝ}

/-- The two estimates hold simultaneously. Only the starting bandwidth
depends on the exponent η, while all four factors depend on dimension. -/
theorem power_law (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop,
      let m := ⌊(N : ℝ)^(1+η)⌋₊
      let b := (N : ℝ)^(-(1+η))
      let S := (η⁻¹)^h
      (ENNReal.ofReal (S / (2 * (4 * (h : ℝ))^h)) ≤ normingLoss (Axes h) N m ∧
        normingLoss (Axes h) N m ≤ ENNReal.ofReal (3 * (12 * ((h : ℝ)+1))^h * S)) ∧
      (S / (2 * (2 * (h : ℝ))^h) ≤ missingLoss (Axes h) N b ∧
        missingLoss (Axes h) N b ≤ 3 * (24 * ((h : ℝ)+1))^h * S) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), sampling_law hh hη hη1,
    missing_law hh hη hη1] with N hN hs hr
  intro m b S
  have hn : 1 ≤ N := by omega
  have hp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hn' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b < 1 := rpow_lt_one_of_one_lt_of_neg hn' (by linarith)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · apply le_norming
    rintro B ⟨W, hw, hW⟩
    exact (div_le_iff₀' (by positivity)).mpr (hs.1 W hw B hW.real)
  · obtain ⟨W, _, hw, hW⟩ := hs.2
    exact norming_le hn ⟨W, hw, hW.complex⟩
  · exact (div_le_iff₀' (by positivity)).mpr (hr.1 _ (missing_controls (Axes h) N hb'))
  · exact missing_le hn hb hr.2

/-- Bounded optimal loss is equivalent to a fixed power saving in the
missing volume. The domain condition allows null sets. -/
theorem bounded_missing_iff {b : ℕ → ℝ} (hh : 1 ≤ h)
    (hb : ∀ᶠ N in atTop, 0 ≤ b N ∧ b N < 1) :
    (∃ B : ℝ, ∀ᶠ N : ℕ in atTop, missingLoss (Axes h) N (b N) ≤ B) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, b N ≤ (N : ℝ)^(-(1+η)) := by
  constructor
  · rintro ⟨B, hB⟩
    have hc : ∀ᶠ N : ℕ in atTop, Controls (Axes h) N (b N) B := by
      filter_upwards [hb, hB] with N hv he
      exact (missing_controls _ N hv.2).raise he
    obtain ⟨η, hp, _, hη⟩ := (bounded_loss_iff hh).mp ⟨B, hc⟩
    exact ⟨η, hp, hη⟩
  · rintro ⟨η, hp, hη⟩
    have hcap : ∀ᶠ N : ℕ in atTop, b N ≤ (N : ℝ)^(-(1 + min η 1)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hη] with N hn hN
      exact hN.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (neg_le_neg (add_le_add_right (min_le_left _ _) _)))
    obtain ⟨B, hB⟩ := (bounded_loss_iff hh).mpr
      ⟨min η 1, lt_min hp zero_lt_one, min_le_right _ _, hcap⟩
    refine ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hb, hB] with N hn hv hc
    exact missing_le hn hv.1 hc

end HyperbolicCross.Optimal
