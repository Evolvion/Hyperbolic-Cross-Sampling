import HyperbolicCross.LargeInterpolation

/-!
# Univariate observed-set inequality

A degree-`m` trigonometric polynomial becomes an algebraic polynomial of
degree at most `2m` with the same modulus. Use `2m+1` quantile points of the
closed sublevel set and compare their chord lengths with a regular polygon.
-/

open AddCircle MeasureTheory

namespace HyperbolicCross

/-- On any observed set of mass at least `q`, the amplification is bounded
by `(2/q)^(2m)`. The sample points can be chosen in the closed sublevel set,
so an almost-everywhere bound suffices. -/
theorem circle_large_bound {m : ℕ} {v : UnitAddCircle → ℂ} (hv : v ∈ circleSpace m)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {A : Set UnitAddCircle}
    (hvol : q ≤ haarAddCircle.real A) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ᵐ t ∂haarAddCircle, t ∈ A → ‖v t‖ ≤ c) (t : UnitAddCircle) :
    ‖v t‖ ≤ (2/q)^(2*m)*c := by
  obtain ⟨p,hp,he⟩ := circle_polynomial_norm hv
  let B := {u : UnitAddCircle | ‖p.eval (toCircle u : ℂ)‖ ≤ c}
  have hclosed : IsClosed B := by
    have hu : Continuous (fun u : UnitAddCircle => (toCircle u : ℂ)) :=
      continuous_subtype_val.comp continuous_toCircle
    exact isClosed_le (p.continuous.comp hu).norm continuous_const
  have hB : q ≤ haarAddCircle.real B := by
    refine hvol.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hgood] with u hu
    intro hA
    change ‖p.eval (toCircle u : ℂ)‖ ≤ c
    rw [he]
    exact hu hA
  have hlift : IsClosed (((↑) : ℝ → UnitAddCircle) ⁻¹' B) :=
    hclosed.preimage (AddCircle.continuous_mk' (1:ℝ))
  obtain ⟨x,hx,hs⟩ := Large.quantile_nodes hlift hq
    (Large.lifted_mass hclosed.measurableSet hB) (2*m+1)
  rw [← he]
  exact Large.interpolation_bound (v := fun i => Large.turn (x i))
    (Nat.lt_succ_of_le hp) hq hc (fun i => Large.turn_norm _)
    (Large.quantile_chords hq hq1 hs) hx (Circle.norm_coe _)

/-- The large-missing-set estimate with an absolute constant. -/
theorem circle_large : ∃ K : ℝ, 1 ≤ K ∧ ∀ (m : ℕ), 1 ≤ m → ∀ v ∈ circleSpace m,
    ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ A : Set UnitAddCircle, MeasurableSet A →
      q ≤ haarAddCircle.real A → ∀ c : ℝ, 0 ≤ c →
        (∀ᵐ t ∂haarAddCircle, t ∈ A → ‖v t‖ ≤ c) →
          ∀ t, ‖v t‖ ≤ (K/q)^(2*m)*c := by
  refine ⟨2, by norm_num, ?_⟩
  intro m _ v hv q hq hq1 A _ hvol c hc hgood t
  exact circle_large_bound hv hq hq1 hvol hc hgood t

end HyperbolicCross
