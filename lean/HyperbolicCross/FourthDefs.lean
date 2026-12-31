import HyperbolicCross.EnergyFourier
import HyperbolicCross.Packing

/-!
# Grouping the frequency cross by the sizes of all its coordinates
-/

open UnitAddTorus

noncomputable section
namespace HyperbolicCross.Energy

variable {d : ℕ}

def levels (k : Fin d → ℤ) : Fin d → ℕ :=
  fun i => Nat.log 2 (max 1 (k i).natAbs)

def band (N : ℕ) (a : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  (spectrum (Fin d) N).filter (fun k => levels k = a)

def series (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x : Fin d → UnitAddCircle) : ℂ :=
  ∑ k ∈ s, c k * mFourier k x

def multiplied (s t : Finset (Fin d → ℤ)) (u : Fin d → ℤ) :=
  (s ×ˢ t).filter (fun p => p.1 + p.2 = u)

def ratio := Real.sqrt (1 / Real.sqrt 2)

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_lt : ratio < 1 := by
  simpa [ratio] using Real.sqrt_lt_sqrt (by positivity) Packing.dyadic_ratio_lt_one

end HyperbolicCross.Energy
