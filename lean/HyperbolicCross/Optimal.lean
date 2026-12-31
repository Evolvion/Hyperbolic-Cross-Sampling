import HyperbolicCross.OptimalPower
import HyperbolicCross.VolumeLaw

/-!
# Sharp exceptional volumes at the least constant

All three estimates in the opening statements use the same torus, indexed
by one distinguished coordinate and h ordinary coordinates.
-/

open Filter Real

noncomputable section

namespace HyperbolicCross.Optimal

open Volume

variable {h : ℕ}

private def axesEquiv (h : ℕ) : Fin (h+1) ≃ Axes h :=
  Fintype.equivOfCardEq (by simp [Axes])

/-- Global bounds for the least admissible constant, with the matching
profile in the entire small-volume range. -/
theorem volume_law (hh : 1 ≤ h) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → b < 1 →
      let R := missingLoss (Axes h) N b
      c * (profile h N b + exp (c*N*(-log (1-b)))) ≤ R ∧
      R ≤ D * (profile h N b + exp (D*N*(-log (1-b)))) ∧
      (b ≤ c*width N/N → c * profile h N b ≤ R ∧ R ≤ D * profile h N b) := by
  obtain ⟨c, D, hc, hd, hlaw⟩ := HyperbolicCross.volume_law hh
  refine ⟨c, D, hc, hd, ?_⟩
  intro N hN b hb hb' R
  have hn : 1 ≤ N := by omega
  have hc : Controls (Fin (h+1)) N b R :=
    (missing_controls (Axes h) N hb').reindex (axesEquiv h).symm
  obtain ⟨hl, hu, hs⟩ := hlaw N hN b hb hb'
  refine ⟨hl R hc, missing_le hn hb.le (hu.reindex (axesEquiv h)), ?_⟩
  intro hsmall
  obtain ⟨hsl, hsu⟩ := hs hsmall
  exact ⟨hsl R hc, missing_le hn hb.le (hsu.reindex (axesEquiv h))⟩

/-- Above the transition, the least loss itself divided by H^h diverges. -/
theorem transition_divergence (h : ℕ) {b : ℕ → ℝ}
    (hb : ∀ᶠ N in atTop, b N < 1)
    (hlim : Tendsto (fun N : ℕ => (N:ℝ)*b N / width N) atTop atTop) :
    Tendsto (fun N => missingLoss (Axes h) N (b N) / (height N)^h) atTop atTop := by
  apply Volume.transition_divergence _ _ hlim
  · filter_upwards [hb, hlim.eventually (eventually_gt_atTop 0)] with N hu hp
    refine ⟨?_, hu⟩
    by_contra! hneg
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg) (width_pos N).le)
  · filter_upwards [hb] with N hu
    exact (missing_controls _ N hu).reindex (axesEquiv h).symm

end HyperbolicCross.Optimal
