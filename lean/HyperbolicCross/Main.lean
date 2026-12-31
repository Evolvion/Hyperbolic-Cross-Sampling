import HyperbolicCross.Power
import HyperbolicCross.LogUpper
import HyperbolicCross.VolumeLower
import HyperbolicCross.Exponential

/-!
# Statements for all sample budgets and missing volumes

The conclusions are expressed before taking an infimum. The sample-budget
bound holds for every finite norming set, including small bandwidths. The
volume lower estimate is unconditional and uses both the product witnesses
and the one-axis example. See Power for fixed exponents and the two criteria.
-/

open Filter Real

noncomputable section
namespace HyperbolicCross

variable {h N m : ℕ} {B b κ : ℝ}

/-- The factor on the right of the uniform sampling estimate. -/
def rate (h N m : ℕ) : ℝ :=
  (1 + log N / (1 + log ((m : ℝ) / N))) ^ h

/-- The lower estimate holds for every integer bandwidth at least two. -/
theorem sampling_lower (hh : 1 ≤ h) (hN : 2 ≤ N) (hm : N ≤ m)
    {W : Finset (Axes h → UnitAddCircle)} (hw : W.card ≤ m) (hW : Norms N W B) :
    rate h N m ≤ 2*(43*(h:ℝ)^2)^h*B := by
  have hb := hW.one_le (by omega)
  by_cases hn : 2^(2*(h+1)) ≤ N
  · exact hW.log_bound hw hh hn hm (by linarith)
  have hlo : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc : log N ≤ log ((2:ℝ)^(2*(h+1))) :=
    log_le_log (by positivity) (by exact_mod_cast (le_of_not_ge hn))
  rw [log_pow] at hc
  push_cast at hc
  have ht := log_nonneg ((one_le_div (by positivity : 0 < (N:ℝ))).mpr
    (by exact_mod_cast hm : (N:ℝ) ≤ m))
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have he : 1 + log N / (1 + log ((m:ℝ) / N)) ≤ 43*(h:ℝ)^2 := by
    have hu := div_le_self (log_nonneg hlo) (by linarith : 1 ≤ 1 + log ((m:ℝ) / N))
    have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2:ℝ)*(h+1))]
  have hl := log_nonneg hlo
  exact (pow_le_pow_left₀ (by positivity) he h).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) hb))

/-- The matching upper bound has a threshold uniform in the sample budget. -/
theorem sampling_upper (hh : 1 ≤ h) (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      (N : ℝ) * (log N) ^ ((h : ℝ) + κ) ≤ (m : ℝ) →
        ∃ W : Finset (Axes h → UnitAddCircle), W.Nonempty ∧ W.card ≤ m ∧
          Norms N W (C * rate h N m) := by
  obtain ⟨C, hc, hU⟩ := sampling_log_upper hh hk (Axes h) (by simp [Axes])
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), hU] with N hn hu
  intro m hm
  obtain ⟨W, hw, hW⟩ := hu m hm
  exact ⟨W, hW.nonempty hn, hw, hW⟩

/-- The shape term in the estimate of exceptional volumes. -/
def profile (h N : ℕ) (b : ℝ) : ℝ :=
  (1 + (Nat.log 2 N : ℝ) / (log (2 + (Nat.log 2 N : ℝ)) +
    max 0 (log (1/((N:ℝ)*b)))))^h

theorem Controls.one_le {ι : Type} [Fintype ι] (hc : Controls ι N b B)
    (hn : 1 ≤ N) (hb : 0 ≤ b) : 1 ≤ B := by
  simpa using hc (fun _ => 1) (one_mem hn) ∅ MeasurableSet.empty
    (by simpa using hb) 1 zero_le_one (by simp) 0

/-- The whole lower estimate for exceptional sets of arbitrary measure. -/
theorem missing_lower (hh : 1 ≤ h) (hn : 2 ≤ N) (hb : 0 < b) (hb' : b < 1)
    (hc : Controls (Axes h) N b B) :
    profile h N b + exp (log 4 / 8 * N * (-log (1 - b))) ≤ (2*(8*(h:ℝ)^2)^h+4)*B := by
  have hn' : 1 ≤ N := by omega
  rw [add_mul]
  refine add_le_add ?_ ?_
  · by_cases hN : 2^(2*(h+1)) ≤ N
    · exact volume_lower hh hN hb hc
    let L := Nat.log 2 N
    have hl : L < 2*(h+1) := Nat.log_lt_of_lt_pow (by omega) (by omega)
    have hl' : (L:ℝ) < 2*((h:ℝ)+1) := by exact_mod_cast hl
    have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
    let u := max 0 (log (1/((N:ℝ)*b)))
    have hu : 0 ≤ u := le_max_left _ _
    have hv : 0.6 ≤ log (2+(L:ℝ))+u := by
      linarith [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ) < 2)
        (by simp : (2:ℝ) ≤ 2+L)]
    have hp : 0 < log (2+(L:ℝ))+u := by linarith
    have he : 1 + (L:ℝ)/(log (2+(L:ℝ))+u) ≤ 8*(h:ℝ)^2 := by
      rw [← le_sub_iff_add_le', div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 8*(h:ℝ)^2-1 by nlinarith)]
    exact (pow_le_pow_left₀ (by positivity) he h).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
        (le_mul_of_one_le_right (by positivity) (hc.one_le hn' hb.le)))
  · simpa only [one_div, log_inv] using hc.exponential_lower hn' hb hb'

end HyperbolicCross
