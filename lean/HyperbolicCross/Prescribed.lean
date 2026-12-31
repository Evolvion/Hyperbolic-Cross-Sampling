import HyperbolicCross.Main
import HyperbolicCross.Dimension
import HyperbolicCross.OptimalPower

/-!
# Sampling budgets at a prescribed loss

The power-law constants can be inverted before taking infima. The threshold
in the bandwidth is independent of the prescribed loss B, and the same pair
of dimension-dependent constants works for both observation models.
-/

open Filter Real
noncomputable section
namespace HyperbolicCross

variable {h N m : ℕ} {B η D : ℝ} {W : Finset (Axes h → UnitAddCircle)}

private theorem inverse_root (hh : 1 ≤ h) (hD : 0 < D) (hη : 0 < η) :
    (η⁻¹)^h ≤ D ↔ D^(-(1:ℝ)/h) ≤ η := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from hh)
  rw [← Real.rpow_le_rpow_iff_of_neg hD (by positivity)
    (show -(1:ℝ)/h < 0 by exact div_neg_of_neg_of_pos (by norm_num) hp),
    ← Real.rpow_natCast_mul (by positivity),
    show (h:ℝ)*(-(1:ℝ)/h) = -1 by field_simp, Real.rpow_neg_one, inv_inv]

private theorem sufficient_root (hh : 1 ≤ h) (hD : 0 < D) (hB : 0 < B) (hη : 0 < η) :
    D*(η⁻¹)^h ≤ B ↔ D^(1/(h:ℝ)) * B^(-(1:ℝ)/h) ≤ η := by
  rw [mul_comm D, ← le_div_iff₀ hD, inverse_root hh (div_pos hB hD) hη,
    Real.div_rpow hB.le hD.le, div_eq_mul_inv, ← Real.rpow_neg hD.le, neg_div, neg_neg,
    mul_comm]

private theorem budget_of_rate (hh : 1 ≤ h) (hN : 2 ≤ N)
    (hm : N ≤ m) (hb : 0 < B) (hr : rate h N m ≤ 2*(43*(h:ℝ)^2)^h*B) :
    exp (-1) * (N:ℝ)^(1 + (2*(43*(h:ℝ)^2)^h)^(-(1:ℝ)/h) * B^(-(1:ℝ)/h)) ≤ m := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hm0 : 0 < (m:ℝ) := hn0.trans_le (by exact_mod_cast hm)
  have hl := Real.log_pos hn
  have hx := Real.log_nonneg ((one_le_div hn0).mpr (by exact_mod_cast hm : (N:ℝ) ≤ m))
  let T := 1 + log ((m:ℝ)/N)
  let D := 2*(43*(h:ℝ)^2)^h
  have ht : 0 < T := by unfold T; positivity
  have hd : 0 < D := by unfold D; positivity
  have hpow : ((T / log N)⁻¹)^h ≤ D * B := by
    rw [inv_div]
    refine le_trans ?_ hr
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) h
  have hroot := (inverse_root hh (mul_pos hd hb) (div_pos ht hl)).mp hpow
  rw [Real.mul_rpow hd.le hb.le, le_div_iff₀ hl] at hroot
  unfold T at hroot
  rw [Real.log_div hm0.ne' hn0.ne'] at hroot
  apply (Real.log_le_log_iff (by positivity) hm0).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hn0]
  unfold D at hroot
  linarith

/-- Every admissible design has this sample cost for every bandwidth ≥ 2.
Injectivity supplies the initial comparison N ≤ m. -/
theorem Norms.prescribed_budget (hW : Norms N W B) (hh : 1 ≤ h) (hN : 2 ≤ N)
    (hw : W.card ≤ m) :
    exp (-1) * (N:ℝ)^(1 + (2*(43*(h:ℝ)^2)^h)^(-(1:ℝ)/h) * B^(-(1:ℝ)/h)) ≤ m := by
  have hm := hW.bandwidth_le_card.trans hw
  exact budget_of_rate hh hN hm (zero_lt_one.trans_le (hW.one_le (by omega)))
    (sampling_lower hh hN hm hw hW)

/-- A bound on the infimum gives the same cost without assuming an
optimal sampling set exists. A feasible set at B+1 is used only for rank. -/
theorem Optimal.prescribed_budget (hh : 1 ≤ h) (hN : 2 ≤ N) (hB : 0 < B)
    (hc : Recovery.normingLoss (Axes h) N m ≤ ENNReal.ofReal B) :
    exp (-1) * (N:ℝ)^(1 + (2*(43*(h:ℝ)^2)^h)^(-(1:ℝ)/h) * B^(-(1:ℝ)/h)) ≤ m := by
  have hi : ENNReal.ofReal B < ENNReal.ofReal (B+1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨W, hw, hW⟩ := Optimal.design_above (hc.trans_lt hi)
  have hm := hW.real.bandwidth_le_card.trans hw
  apply budget_of_rate hh hN hm hB
  have he := (Optimal.sampling_lower hh hN hm).trans hc
  exact (div_le_iff₀' (by positivity)).mp ((ENNReal.ofReal_le_ofReal_iff hB.le).mp he)


/-- Dimension constant for the necessary saving in either problem. -/
def savingLower (h : ℕ) : ℝ := (2*(4*(h:ℝ))^h)^(-(1:ℝ)/h)

/-- Dimension constant for the sufficient saving in either problem. -/
def savingUpper (h : ℕ) : ℝ := (3*(24*((h:ℝ)+1))^h)^(1/(h:ℝ))

theorem saving_constants (hh : 1 ≤ h) :
    0 < savingLower h ∧ 0 < savingUpper h := by
  unfold savingLower savingUpper
  constructor <;> positivity

/-- Above this fixed loss threshold the sufficient saving belongs to (0,1]. -/
theorem saving_threshold (hh : 1 ≤ h) (hB : 3*(24*((h:ℝ)+1))^h ≤ B) :
    0 < savingUpper h * B^(-(1:ℝ)/h) ∧ savingUpper h * B^(-(1:ℝ)/h) ≤ 1 := by
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  refine ⟨mul_pos (saving_constants hh).2 (by positivity), ?_⟩
  apply (sufficient_root hh (by positivity) hb zero_lt_one).mp
  simpa only [inv_one, one_pow, mul_one] using hB

/-- At every fixed power, a single bandwidth threshold works for all
positive target losses. The upper implication constructs both guarantees.
Below the lower threshold neither guarantee holds. -/
theorem prescribed_power (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, 0 < B →
      (savingUpper h * B^(-(1:ℝ)/h) ≤ η →
        Design (Axes h) N ⌊(N:ℝ)^(1+η)⌋₊ B ∧
        Controls (Axes h) N ((N:ℝ)^(-(1+η))) B) ∧
      (η < savingLower h * B^(-(1:ℝ)/h) →
        ¬ Design (Axes h) N ⌊(N:ℝ)^(1+η)⌋₊ B ∧
        ¬ Controls (Axes h) N ((N:ℝ)^(-(1+η))) B) := by
  filter_upwards [sampling_law hh hη hη1, missing_law hh hη hη1] with N hsam hvol
  intro B hB
  constructor
  · intro hs
    have hu : 3*(24*((h:ℝ)+1))^h * (η⁻¹)^h ≤ B :=
      (sufficient_root hh (by positivity) hB hη).mpr hs
    constructor
    · obtain ⟨W, _, hw, hW⟩ := hsam.2
      refine ⟨W, hw, hW.complex.restrict le_rfl (le_trans ?_ hu)⟩
      gcongr
      norm_num
    · intro f hf E hE he c hc hobs x
      exact (hvol.2 f hf E hE he c hc hobs x).trans (mul_le_mul_of_nonneg_right hu hc)
  · intro hs
    have fail : ¬ (η⁻¹)^h ≤ 2*(4*(h:ℝ))^h*B := by
      intro hbound
      have hh' := (inverse_root hh (by positivity) hη).mp hbound
      rw [Real.mul_rpow (by positivity) hB.le] at hh'
      exact hs.not_ge hh'
    constructor
    · rintro ⟨W, hw, hW⟩
      exact fail (hsam.1 W hw B hW.real)
    · intro hc
      refine fail ((hvol.1 B hc).trans ?_)
      gcongr
      norm_num

/-- For every eventually controlled volume sequence there is a strictly
larger, eventually controlled power law if the loss may change. -/
theorem no_largest_missing_power {b : ℕ → ℝ} (hh : 1 ≤ h)
    (hc : ∀ᶠ N : ℕ in atTop, Controls (Axes h) N (b N) B) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      b N < (N:ℝ)^(-(1+δ)) ∧ Controls (Axes h) N ((N:ℝ)^(-(1+δ))) C := by
  obtain ⟨η, hη, hη1, hsmall⟩ := bounded_loss_necessary hh hc
  have hp := half_pos hη
  have hu : η/2 ≤ 1 := by linarith
  refine ⟨η/2, 3*(24*((h:ℝ)+1))^h*((η/2)⁻¹)^h, hp, hu, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), hsmall, missing_law hh hp hu] with N hn hs hv
  have hn' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  exact ⟨hs.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith)), hv.2⟩


/-- The same thresholds for the two optimal constants. Failure is strict
even at the infimum, independently of attainment for sampling. -/
theorem Optimal.prescribed_power (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, 0 < B →
      let S := Recovery.normingLoss (Axes h) N ⌊(N:ℝ)^(1+η)⌋₊
      let R := missingLoss (Axes h) N ((N:ℝ)^(-(1+η)))
      (savingUpper h * B^(-(1:ℝ)/h) ≤ η → S ≤ ENNReal.ofReal B ∧ R ≤ B) ∧
      (η < savingLower h * B^(-(1:ℝ)/h) → ENNReal.ofReal B < S ∧ B < R) := by
  filter_upwards [Optimal.power_law hh hη hη1] with N hN
  intro B hB S R
  constructor
  · intro hs
    have hu : 3*(24*((h:ℝ)+1))^h * (η⁻¹)^h ≤ B :=
      (sufficient_root hh (by positivity) hB hη).mpr hs
    refine ⟨hN.1.2.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hu)), hN.2.2.trans hu⟩
    gcongr
    norm_num
  · intro hs
    have ht : B < (η⁻¹)^h / (2*(4*(h:ℝ))^h) := by
      rw [lt_div_iff₀' (by positivity)]
      by_contra! hle
      have hh' := (inverse_root hh (by positivity) hη).mp hle
      rw [Real.mul_rpow (by positivity) hB.le] at hh'
      exact hs.not_ge hh'
    refine ⟨((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ht).trans_le hN.1.1,
      ht.trans_le (le_trans ?_ hN.2.1)⟩
    gcongr
    norm_num

end HyperbolicCross
