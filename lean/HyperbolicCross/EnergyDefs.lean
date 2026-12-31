import HyperbolicCross.Slices
import HyperbolicCross.Slicing
import HyperbolicCross.PropagationStep

/-!
# Shared statements for the mean-square argument
-/

noncomputable section
namespace HyperbolicCross.Energy

open MeasureTheory AddCircle UnitAddTorus ComplexConjugate

variable {ι : Type} [Fintype ι]

/-- Partial Fourier coefficient with respect to the normalized product measure. -/
def coeff (f : (ι → UnitAddCircle) → ℂ) (k : ι → ℤ) : ℂ :=
  ∫ x, f x * conj (mFourier k x) ∂torusMeasure ι

def mass (f : (ι → UnitAddCircle) → ℂ) : ℝ :=
  ∫ x, ‖f x‖^2 ∂torusMeasure ι

def powerSum (s : Finset (ι → ℤ)) (f : (ι → UnitAddCircle) → ℂ) : ℝ :=
  ∑ k ∈ s, ‖coeff f k‖^2

def cost (k : ι → ℤ) : ℕ := ∏ i, max 1 (k i).natAbs

def group (N : ℕ) (k : ι → ℤ) : ℕ := Nat.log 2 (N / cost k)

def spectrum (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : ι => Finset.Icc (-(N:ℤ)) (N:ℤ))).filter
    (fun k => cost k ≤ N)

def block (ι : Type) [Fintype ι] (N j : ℕ) : Finset (ι → ℤ) :=
  (spectrum ι N).filter (fun k => group N k = j)

/-- The small-set exponential circle bound used by the mean-square induction. -/
def CircleInput (C : ℝ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ v ∈ circleSpace m,
    ∀ Y : Set UnitAddCircle, MeasurableSet Y → haarAddCircle.real Y ≤ 1/8 →
      ∀ c : ℝ, 0 ≤ c → (∀ t ∈ Yᶜ, ‖v t‖ ≤ c) →
        ∀ t, ‖v t‖ ≤ Real.exp (C * ((m:ℝ) * haarAddCircle.real Y)) * c

/-- Fixed-exponent Nikol'skii inequality in a dimension, with the factor squared. -/
def Fourth (ι : Type) [Fintype ι] (P : ℝ) : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ f ∈ crossSpace ι M,
    (∫ x, ‖f x‖^4 ∂torusMeasure ι) ≤ P^2 * M * (mass f)^2

/-- Uniform propagation at all integer bandwidths. -/
def Estimate (ι : Type) [Fintype ι] (δ A : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ f ∈ crossSpace ι N,
    ∀ E, MeasurableSet E → (torusMeasure ι).real E ≤ δ →
      mass f ≤ A * Real.exp (A * ((N:ℝ) * (torusMeasure ι).real E)) *
        (∫ x in Eᶜ, ‖f x‖^2 ∂torusMeasure ι)

end HyperbolicCross.Energy
