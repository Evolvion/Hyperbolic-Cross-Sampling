import HyperbolicCross.VolumeUpper
import HyperbolicCross.KernelLocal

/-!
# Sharp exceptional volumes

All three estimates are now theorems about trigonometric polynomials on
the actual probability torus. Neither the global nor the small-volume
conclusion needs an additional analytic hypothesis.
-/

namespace HyperbolicCross

/-- Two-sided bounds for every bandwidth and every positive missing
volume below one, including the matching range up to c J/N. -/
theorem volume_law {h : ℕ} (hh : 1 ≤ h) : Volume.Law h := by
  obtain ⟨F,hF,hshort⟩ := Kernel.short h
  obtain ⟨G,hG,hcrude⟩ := Kernel.crude h
  obtain ⟨C,hC,hloc⟩ := Kernel.volume_local hh
  exact Volume.law_of_bounds hh hF hG hC hshort hcrude hloc

end HyperbolicCross

