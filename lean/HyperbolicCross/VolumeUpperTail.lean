import HyperbolicCross.VolumeUpperLocal

/-!
# The exponential range of missing volumes

For volumes above the propagation cutoff, relax the coordinates by slicing.
Below the cutoff and past the logarithmic transition, the polynomial factor
in the crude estimate is absorbed by increasing the exponential rate.
-/

open Real
noncomputable section
namespace HyperbolicCross.Volume

variable {h N : ℕ} {b α C F G : ℝ}

/-- The large-volume exponential rate obtained by slicing. -/
def sliceRate (h : ℕ) : ℝ := 2*((h:ℝ)+1)*(1 + 4*((h:ℝ)+2)/cutoff h)

lemma sliceRate_pos (h : ℕ) : 0 < sliceRate h := by
  have hp := cutoff_pos h
  unfold sliceRate
  positivity

/-- Above the propagation cutoff, the remaining observed mass suffices by
the univariate interpolation inequality and Fubini. -/
theorem slicing_upper (hb : b < 1) (hlarge : cutoff h ≤ b) (N : ℕ) :
    Controls (Fin (h+1)) N b (exp (sliceRate h * N * (-log (1-b)))) := by
  have hα := sub_pos.mpr hb
  have hh := (circle_remez N).controls_linear (Fin (h+1)) hα
  rw [sub_sub_cancel, Fintype.card_fin] at hh
  refine hh.raise ((log_le_iff_le_exp (by positivity)).mp ?_)
  rw [log_pow, log_div (by positivity) hα.ne']
  push_cast
  let a := 4*((h:ℝ)+2)
  let β := -log (1-b)
  have ha : 0 < a := by unfold a; positivity
  have hp := cutoff_pos h
  have hβ : cutoff h ≤ β := hlarge.trans (beta_ge hb)
  have hlog : log a + β ≤ (1 + a/cutoff h)*β := by
    have hu : a ≤ a/cutoff h * β := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      exact mul_le_mul_of_nonneg_left hβ ha.le
    linarith only [hu, log_le_sub_one_of_pos ha]
  rw [show (h:ℝ)+1+1 = (h:ℝ)+2 by ring, sub_eq_add_neg]
  change 2*(N:ℝ)*((h:ℝ)+1)*(log a + β) ≤ 2*((h:ℝ)+1)*(1+a/cutoff h)*N*β
  exact (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ 2*(N:ℝ)*((h:ℝ)+1))).trans_eq (by ring)

/-- Past the transition, raising `H` to the `h`th power costs only an
additional fixed exponential factor. -/
lemma height_absorbed (ha : 0 < α) (hlarge : α * width N ≤ (N:ℝ)*b) :
    (height N)^h ≤ exp (((h:ℝ)/α)*N*b) := by
  have hp := zero_lt_one.trans_le (height_one N)
  have hj : log (height N) ≤ width N :=
    log_le_log hp (le_add_of_nonneg_left zero_le_one)
  have hlog : log (height N) ≤ (N:ℝ)*b/α :=
    hj.trans ((le_div_iff₀' ha).mpr hlarge)
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) h)).trans_eq (by
    simp only [div_eq_mul_inv]
    ring)

theorem Crude.exponential (hcrude : Crude h G) (hg : 1 ≤ G) (ha : 0 < α)
    (hN : 2 ≤ N) (hb : 0 < b) (hb' : b ≤ cutoff h) (hlarge : α*width N ≤ (N:ℝ)*b) :
    Controls (Fin (h+1)) N b (G*exp ((G + (h:ℝ)/α)*N*(-log (1-b)))) := by
  have hg0 := zero_lt_one.trans_le hg
  refine (hcrude N hN b hb hb').raise ?_
  calc
    _ ≤ G * exp (((h:ℝ)/α)*N*b) * exp (G*N*b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (height_absorbed ha hlarge) hg0.le) (by positivity)
    _ = G * exp ((G + (h:ℝ)/α)*N*b) := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (beta_ge (hb'.trans_lt (cutoff_lt h))) (by positivity))) hg0.le

/-- Increasing the common coefficient enlarges both the prefactor and the rate. -/
lemma exp_raise {D K : ℝ} (hk : K ≤ D) (hc : 0 ≤ C) (hcd : C ≤ D)
    (hb : 0 < b) (hb' : b < 1) (N : ℕ) :
    C * exp (K*N*(-log (1-b))) ≤ D * exp (D*N*(-log (1-b))) := by
  have hβ := hb.trans_le (beta_ge hb')
  exact mul_le_mul hcd (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) hβ.le))
      (exp_pos _).le (hc.trans hcd)

/-- For any fixed positive multiple of `J/N`, an exponential bound holds
beyond that volume. -/
theorem exponential_upper (ha : 0 < α) (hg : 1 ≤ G) (hcrude : Crude h G) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → b < 1 →
      α*width N ≤ (N:ℝ)*b →
        Controls (Fin (h+1)) N b (K*exp (K*N*(-log (1-b)))) := by
  let K := max (sliceRate h) (G + (h:ℝ)/α)
  have hk : G ≤ K := (le_add_of_nonneg_right (by positivity : 0 ≤ (h:ℝ)/α)).trans
    (le_max_right _ _)
  have hk1 := hg.trans hk
  refine ⟨K,hk1,?_⟩
  intro N hN b hb hb' hlarge
  rcases le_total b (cutoff h) with hs|hs
  · exact (hcrude.exponential hg ha hN hb hs hlarge).raise
      (exp_raise (le_max_right _ _) (zero_le_one.trans hg) hk hb hb' N)
  · refine (slicing_upper hb' hs N).raise ?_
    simpa only [one_mul] using
      exp_raise (show sliceRate h ≤ K from le_max_left _ _) zero_le_one hk1 hb hb' N

/-- Combine the two ranges, using a common constant in the prefactor and
the exponent, uniformly for all bandwidths and all positive volumes below one. -/
theorem upper (hh : 1 ≤ h) (hf : 1 ≤ F) (hg : 1 ≤ G) (hc : 1 ≤ C)
    (hshort : Short h F) (hcrude : Crude h G) (hloc : Local h C) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b → b < 1 →
      Controls (Fin (h+1)) N b (D*(profile h N b + exp (D*N*(-log (1-b))))) := by
  obtain ⟨R,hr,hprofile⟩ := profile_upper hh hf hg hc hshort hcrude hloc
  obtain ⟨K,hk,htail⟩ := exponential_upper (transition_pos h hc) hg hcrude
  let D := max R K
  have hd : 0 < D := hr.trans_le (le_max_left _ _)
  refine ⟨D,hd,?_⟩
  intro N hN b hb hb'
  have hp := zero_le_one.trans (profile_one h N b)
  rw [mul_add]
  rcases le_total ((N:ℝ)*b) (transition h C*width N) with hs|hs
  · refine (hprofile N hN b hb hs).raise ?_
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hp).trans
      (le_add_of_nonneg_right (by positivity))
  · refine (htail N hN b hb hb' hs).raise ?_
    exact (exp_raise (show K ≤ D from le_max_right _ _) (zero_le_one.trans hk)
      (le_max_right _ _) hb hb' N).trans (le_add_of_nonneg_left (mul_nonneg hd.le hp))

end HyperbolicCross.Volume
