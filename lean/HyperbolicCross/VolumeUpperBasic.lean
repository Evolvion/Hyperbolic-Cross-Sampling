import HyperbolicCross.VolumeUpperDefs
import HyperbolicCross.CircleLarge
import HyperbolicCross.EnergyAxes
import HyperbolicCross.Main
import HyperbolicCross.Absorption

/-!
# Normalization and scales for the exceptional-volume estimates

The circle estimate is unconditional, including when the observed norm is
zero. Relabelling coordinates connects the shape witnesses to the product
torus on `Fin (h+1)`.
-/

open MeasureTheory Real
noncomputable section
namespace HyperbolicCross

variable {ι κ : Type} [Fintype ι] [Fintype κ] {h N : ℕ} {b B D : ℝ}

/-- The algebraic interpolation bound supplies the univariate input to slicing. -/
theorem circle_remez (N : ℕ) : CircleRemez N := by
  intro f hf q hq hq1 A _ hvol c hc hgood t
  have hh : ∀ᵐ u ∂AddCircle.haarAddCircle, u ∈ A → ‖(f u : ℂ)‖ ≤ c := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hgood
  have hn := circle_large_bound hf hq hq1 hvol hc hh t
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (by norm_num : (2:ℝ) ≤ 4) hq.le) _) hc)

/-- Enlarging the loss preserves control of all exceptional sets. -/
theorem Controls.raise (hc : Controls ι N b B) (h : B ≤ D) : Controls ι N b D := by
  intro f hf E hE he c hp hgood t
  exact (hc f hf E hE he c hp hgood t).trans (mul_le_mul_of_nonneg_right h hp)

/-- Permuting the torus coordinates preserves the observed-set inequality. -/
theorem Controls.reindex (hc : Controls ι N b B) (e : ι ≃ κ) : Controls κ N b B := by
  intro f hf E hE he c hp hgood y
  let p : (ι → UnitAddCircle) → (κ → UnitAddCircle) := fun x => x ∘ e.symm
  have hm := Energy.axes_preserve e
  have hmass : (torusMeasure ι).real (p ⁻¹' E) = (torusMeasure κ).real E :=
    congrArg ENNReal.toReal (hm.measure_preimage hE.nullMeasurableSet)
  have hz : p (y ∘ e) = y := by funext j; simp [p]
  have h := hc (fun x => f (p x)) (cross_reindex e hf) _ (hm.measurable hE)
    (hmass.trans_le he) c hp (hm.quasiMeasurePreserving.ae hgood) (y ∘ e)
  rwa [hz] at h

/-- It suffices to prove a complex bound after normalizing the observed norm
to one. The zero case follows by applying the slicing estimate. -/
theorem controls_of_normalized (hb : b < 1)
    (hn : ∀ f ∈ crossSpace ι N, ∀ E, MeasurableSet E → (torusMeasure ι).real E ≤ b →
      (∀ᵐ x ∂torusMeasure ι, x ∉ E → ‖f x‖ ≤ 1) → ∀ x, ‖f x‖ ≤ B) :
    Controls ι N b B := by
  intro f hf E hE he c hc hgood y
  rcases hc.eq_or_lt with hz|hp
  · have hh := (circle_remez N).controls_linear ι (sub_pos.mpr hb)
    rw [sub_sub_cancel] at hh
    simpa only [← hz, mul_zero] using hh f hf E hE he c hc hgood y
  let g (x : ι → UnitAddCircle) := (c:ℂ)⁻¹ * (f x:ℂ)
  have hg : g ∈ crossSpace ι N := Submodule.smul_mem _ (c:ℂ)⁻¹ hf
  have heq (x) : ‖g x‖ = |f x|/c := by
    unfold g
    rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, div_eq_inv_mul]
  have hbound : ∀ᵐ x ∂torusMeasure ι, x ∉ E → ‖g x‖ ≤ 1 := by
    filter_upwards [hgood] with x hx
    intro hy
    rw [heq, div_le_one hp]
    exact hx hy
  have h := hn g hg E hE he hbound y
  rwa [heq, div_le_iff₀ hp] at h

namespace Volume

lemma height_one (N : ℕ) : 1 ≤ height N := by unfold height; simp

lemma height_le (hN : 2 ≤ N) : height N ≤ (N:ℝ) := by
  have hl : Nat.log 2 N < N := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
  unfold height
  exact_mod_cast (show 1 + Nat.log 2 N ≤ N by omega)

lemma width_half (N : ℕ) : 1/2 ≤ width N := by
  have hh : 2 ≤ 1 + height N := by linarith [height_one N]
  unfold width
  linarith only [log_two_gt_d9, log_le_log (by norm_num) hh]

lemma width_pos (N : ℕ) : 0 < width N := lt_of_lt_of_le (by norm_num) (width_half N)

lemma width_height (N : ℕ) : width N ≤ height N := by
  unfold width
  linarith only [log_le_sub_one_of_pos (show 0 < 1+height N by linarith [height_one N])]

lemma width_le (hN : 2 ≤ N) : width N ≤ (N:ℝ) := (width_height N).trans (height_le hN)

lemma cutoff_pos (h : ℕ) : 0 < cutoff h := by unfold cutoff; positivity

lemma cutoff_lt (h : ℕ) : cutoff h < 1 :=
  pow_lt_one₀ (by norm_num : 0 ≤ (1/16:ℝ)) (by norm_num) (by omega)

lemma penalty_nonneg (N : ℕ) (b : ℝ) : 0 ≤ penalty N b := le_max_left _ _

lemma profile_eq (h N : ℕ) (b : ℝ) :
    profile h N b = (1 + (Nat.log 2 N : ℝ)/(width N + penalty N b))^h := by
  unfold profile width height penalty
  rw [← add_assoc, one_add_one_eq_two]

lemma profile_one (h N : ℕ) (b : ℝ) : 1 ≤ profile h N b := by
  rw [profile_eq]
  have hw := width_pos N
  have hu := penalty_nonneg N b
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

lemma beta_ge (hb : b < 1) : b ≤ -log (1-b) := by
  linarith only [log_le_sub_one_of_pos (sub_pos.mpr hb)]

end Volume
end HyperbolicCross
