import HyperbolicCross.LargeQuantiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Comparing quantile chords to a regular polygon

For a quantile separation `a` and an actual arc length `b`, the endpoint
bounds put `b` in the interval `[q a, q a + (1-q)]`. Concavity of sine
gives a lower bound of `q` times the regular polygon's chord length.
-/

open AddCircle Set Real
noncomputable section
namespace HyperbolicCross.Large

variable {n : ℕ} {a b q : ℝ}

/-- The complex point at parameter `x`, measured in full turns. -/
def turn (x : ℝ) : ℂ := (toCircle (x : UnitAddCircle) : ℂ)

lemma turn_norm (x : ℝ) : ‖turn x‖ = 1 := Circle.norm_coe _

lemma turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  unfold turn
  rw [AddCircle.coe_add, toCircle_add, Circle.coe_mul]

lemma turn_pow (x : ℝ) (n : ℕ) : turn x ^ n = turn (n*x) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, turn, AddCircle.coe_zero, toCircle_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, turn_add]

lemma tick_root (i : Fin n) : turn (tick i) ^ n = 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hone : turn 1 = 1 := by unfold turn; rw [AddCircle.coe_period, toCircle_zero]; rfl
  rw [turn_pow, tick, mul_div_cancel₀ _ (by positivity),
    show (i.val:ℝ)+1 = ((i.val+1:ℕ):ℝ)*1 by push_cast; ring, ← turn_pow, hone, one_pow]

/-- Chord length on the unit circle as a function of oriented arc length. -/
lemma turn_distance (x y : ℝ) (hl : 0 ≤ y-x) (hu : y-x ≤ 1) :
    ‖turn y - turn x‖ = 2 * sin (π*(y-x)) := by
  have he : turn y - turn x = (turn (y-x)-1)*turn x := by
    rw [sub_mul, one_mul, ← turn_add, sub_add_cancel]
  rw [he, norm_mul, turn_norm, mul_one]
  unfold turn
  rw [toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2*π*(y-x)/2 = π*(y-x) by ring,
    Real.norm_eq_abs]
  have hs := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hl)
    (mul_le_of_le_one_right pi_pos.le hu)
  exact abs_of_nonneg (by positivity)

lemma tick_injective : Function.Injective (fun i : Fin n => turn (tick i)) := by
  have hne (i j : Fin n) (h : i < j) : turn (tick j) ≠ turn (tick i) := by
    have hl := sub_pos.mpr (tick_strict h)
    have hu : tick j - tick i < 1 := by linarith [(tick_mem i).1, (tick_mem j).2]
    have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hl)
      (mul_lt_of_lt_one_right pi_pos hu)
    apply sub_ne_zero.mp
    apply norm_pos_iff.mp
    rw [turn_distance _ _ hl.le hu.le]
    positivity
  intro i j h
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (hne _ _ hlt h.symm).elim
  · exact he
  · exact (hne _ _ hgt h).elim

lemma sine_scale (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hl : q*a ≤ b) (hu : b ≤ q*a + (1-q)) :
    q * sin (π*a) ≤ sin (π*b) := by
  rcases hq1.eq_or_lt with he|hlt
  · have hb : b = a := by rw [he] at hl hu; linarith
    rw [hb, he, one_mul]
  let c := (b-q*a)/(1-q)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlt.le)
  have hc1 : c ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
  have haπ : π*a ∈ Icc 0 π := ⟨by positivity, mul_le_of_le_one_right pi_pos.le ha1⟩
  have hcπ : π*c ∈ Icc 0 π := ⟨by positivity, mul_le_of_le_one_right pi_pos.le hc1⟩
  have hs := strictConcaveOn_sin_Icc.concaveOn.2 haπ hcπ hq.le
    (sub_nonneg.mpr hlt.le) (by ring)
  have hid : q*(π*a) + (1-q)*(π*c) = π*b := by
    have hh : (1-q)*c = b-q*a := mul_div_cancel₀ _ (sub_pos.mpr hlt).ne'
    linarith only [congrArg (fun z => π*z) hh]
  simp only [smul_eq_mul, hid] at hs
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hlt.le)
    (sin_nonneg_of_nonneg_of_le_pi hcπ.1 hcπ.2))).trans hs

/-- Each pair of quantile nodes is separated by at least `q` times the
corresponding chord of the regular `n`-gon. -/
theorem quantile_chords (hq : 0 < q) (hq1 : q ≤ 1) {x : Fin n → ℝ}
    (hx : ∀ i j, i ≤ j → q*(tick j - tick i) ≤ x j - x i ∧
      x j - x i ≤ q*(tick j - tick i) + (1-q)) (i j : Fin n) :
    q*‖turn (tick i) - turn (tick j)‖ ≤ ‖turn (x i) - turn (x j)‖ := by
  suffices hh : ∀ l k : Fin n, l ≤ k →
      q*‖turn (tick k) - turn (tick l)‖ ≤ ‖turn (x k) - turn (x l)‖ by
    rcases le_total j i with h|h
    · exact hh _ _ h
    · rw [norm_sub_rev, norm_sub_rev (turn (x i))]
      exact hh _ _ h
  intro l k hlk
  obtain ⟨hl,hu⟩ := hx l k hlk
  have ha := sub_nonneg.mpr (tick_strict.monotone hlk)
  have ha1 : tick k - tick l ≤ 1 := by linarith [(tick_mem l).1, (tick_mem k).2]
  have hb := (mul_nonneg hq.le ha).trans hl
  have hb1 : x k - x l ≤ 1 := by
    linarith only [hu, mul_le_of_le_one_right hq.le ha1]
  rw [turn_distance _ _ ha ha1, turn_distance _ _ hb hb1]
  linarith only [sine_scale hq hq1 ha ha1 hl hu]

end HyperbolicCross.Large
