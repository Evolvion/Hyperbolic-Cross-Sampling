import HyperbolicCross.Transfer

/-!
# Analytic estimates used to bound exceptional volumes

The level is the integer dyadic logarithm of the bandwidth. The two
logarithmic scales coincide with the notation H and J of the volume bound.
-/

open MeasureTheory Real
noncomputable section
namespace HyperbolicCross.Volume

def height (N : ℕ) : ℝ := 1 + (Nat.log 2 N : ℝ)

def width (N : ℕ) : ℝ := log (1 + height N)

def penalty (N : ℕ) (b : ℝ) : ℝ := max 0 (log (1/((N:ℝ)*b)))

def cutoff (h : ℕ) : ℝ := (1/16:ℝ)^(h+2)

def load (h N : ℕ) (b : ℝ) : ℝ := 1 + 16^(h+1)*(N:ℝ)*b

/-- Direct absorption at very small exceptional volumes. -/
def Short (h : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → ∀ s : ℕ, 1 ≤ s →
    C*(N:ℝ)*2^((h+1)*s)*b ≤ 1/2 →
    Controls (Fin (h+1)) N b (C*(1 + (Nat.log 2 N : ℝ)/s)^h)

/-- The global estimate from mean-square propagation. -/
def Crude (h : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → b ≤ cutoff h →
    Controls (Fin (h+1)) N b (C*(height N)^h * exp (C*(N:ℝ)*b))

/-- The two inequalities from the local-volume argument, before fixing the
density and integer spacing. The same M and U occur in both inequalities. -/
def Local (h : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → b ≤ cutoff h →
    ∀ s : ℕ, 1 ≤ s → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    ∀ f ∈ crossSpace (Fin (h+1)) N, ∀ E, MeasurableSet E →
      (torusMeasure (Fin (h+1))).real E ≤ b →
      (∀ᵐ x ∂torusMeasure (Fin (h+1)), x ∉ E → ‖f x‖ ≤ 1) →
      ∃ M U : ℝ, 0 ≤ M ∧ 0 ≤ U ∧ (∀ x, ‖f x‖ ≤ M) ∧
        U ≤ C * exp (C * load h N b) *
          (lam^(-(5:ℝ)/8) * (height N)^((h:ℝ)-1/2) + lam^((1:ℝ)/4) * M) ∧
        M ≤ C*(1+(Nat.log 2 N:ℝ)/s)^h + C*load h N b*2^((h+1)*s) *
          (height N)^((h:ℝ)/(32*((h:ℝ)+1))) * U

end HyperbolicCross.Volume
