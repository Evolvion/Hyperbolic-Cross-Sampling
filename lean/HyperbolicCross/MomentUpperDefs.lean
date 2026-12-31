import HyperbolicCross.Atoms

/-!
# Reproducing kernels at an adjustable integer scale

The two estimates are the integral norm and a pointwise upper bound on the
same continuous convolution kernel. Only the integer scale may vary with
the desired moment.
-/

open MeasureTheory

namespace HyperbolicCross.Kernel

/-- Kernel bounds and exact reproduction for the hyperbolic cross. -/
def Reproduces (ι : Type) [Fintype ι] (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ s : ℕ, 1 ≤ s →
    ∃ K : (ι → UnitAddCircle) → ℂ, Continuous K ∧
      (∫ x, ‖K x‖ ∂torusMeasure ι) ≤
        C * (1 + (Nat.log 2 N : ℝ) / s) ^ (Fintype.card ι - 1) ∧
      (∀ x, ‖K x‖ ≤ C * (N : ℝ) * 2 ^ (Fintype.card ι * s)) ∧
      ∀ f ∈ crossSpace ι N, ∀ x, (∫ y, K (x - y) * f y ∂torusMeasure ι) = f x

end HyperbolicCross.Kernel
