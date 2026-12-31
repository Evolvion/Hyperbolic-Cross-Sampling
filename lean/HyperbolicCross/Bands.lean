import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped ComplexConjugate

/-!
# Even moments with a frequency gap

The cancellation needed here is only the vanishing of one mixed integral
per increment and order. The earlier partial sum may omit the most recent
`r` terms. A tangent bound below and a quadratic remainder above compare
both partial sums at the same earlier point.
-/

noncomputable section
namespace HyperbolicCross

/-- Tangent inequality with any lower bound for the change in the base. -/
lemma bands_tangent {X Y ρ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hd : ρ ≤ X-Y) (k : ℕ) :
    Y^(k+1) + ((k:ℝ)+1)*ρ*Y^k ≤ X^(k+1) := by
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    have hmono : 0 ≤ (X-Y)*(X^(k+1)-Y^(k+1)) := by
      rcases le_total X Y with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hX h _))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hY h _))
    have hstep := mul_le_mul_of_nonneg_right hd (show 0 ≤ Y^(k+1) by positivity)
    push_cast
    simp only [pow_succ] at ih hmono hstep ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hY, hmono, hstep]

/-- Scalar Taylor bound at order `k+1`. Here `ρ` is the part of the change
that is linear in an increment of norm at most `A`. -/
lemma bands_remainder {X Y W ρ A : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X ≤ W)
    (hy : Y ≤ W) (he : X-Y-ρ ≤ A^2) (hd : (X-Y)*ρ ≤ 4*A^2*W) (k : ℕ) :
    X^(k+1) ≤ Y^(k+1) + ((k:ℝ)+1)*ρ*Y^k + ((k:ℝ)+1)*(2*k+1)*A^2*W^k := by
  have hw := hX.trans hx
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    push_cast
    calc
      X^(k+1+1) ≤ X*(Y^(k+1) + ((k:ℝ)+1)*ρ*Y^k + ((k:ℝ)+1)*(2*k+1)*A^2*W^k) :=
        by rw [pow_succ' X (k+1)]; exact mul_le_mul_of_nonneg_left ih hX
      _ = Y^(k+1+1) + ((k:ℝ)+1+1)*ρ*Y^(k+1) +
          X*(((k:ℝ)+1)*(2*k+1)*A^2*W^k) +
          ((k:ℝ)+1)*((X-Y)*ρ)*Y^k + (X-Y-ρ)*Y^(k+1) := by ring
      _ ≤ Y^(k+1+1) + ((k:ℝ)+1+1)*ρ*Y^(k+1) +
          W*(((k:ℝ)+1)*(2*k+1)*A^2*W^k) +
          ((k:ℝ)+1)*(4*A^2*W)*W^k + A^2*W^(k+1) := by gcongr
      _ = _ := by ring

/-- Explicit coefficient in the pointwise remainder. -/
def bandsCoeff (k : ℕ) : ℝ := ((k:ℝ)+1)*(2*k+1)*2^(2*k-1)

lemma bandsCoeff_nonneg (k : ℕ) : 0 ≤ bandsCoeff k := by unfold bandsCoeff; positivity

/-- Compare the two new values at the same centre `s`. Only the newer
displacement `w + z` needs a norm bound. -/
lemma bands_increment (s w z : ℂ) {A : ℝ} (ha : ‖w + z‖ ≤ A) (k : ℕ) :
    ‖s + (w + z)‖^(2*(k+1)) ≤ ‖s+w‖^(2*(k+1)) +
      (2*((k:ℝ)+1))*((z*conj s).re * ‖s‖^(2*k)) +
      bandsCoeff k * A^2 * (‖s‖^(2*k) + A^(2*k)) := by
  let v := w+z
  let ρ := 2*(v*conj s).re
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hsq (y : ℂ) : ‖s+y‖^2 = ‖s‖^2 + ‖y‖^2 + 2*(y*conj s).re := by
    rw [add_comm s, Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.sq_norm, add_comm (Complex.normSq y)]
  have he : ‖s+v‖^2 - ‖s‖^2 - ρ ≤ A^2 := by
    unfold ρ
    linarith only [hsq v, pow_le_pow_left₀ (norm_nonneg v) ha 2]
  have hr : |ρ| ≤ 2*A*(‖s‖+A) := by
    unfold ρ
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2*‖v*conj s‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ ≤ 2*A*(‖s‖+A) := by
        rw [norm_mul, Complex.norm_conj, ← mul_assoc]
        gcongr
        exact le_add_of_nonneg_right hA
  have hd : |‖s+v‖^2 - ‖s‖^2| ≤ 2*A*(‖s‖+A) := by
    have h1 := norm_add_le s v
    have h2 := norm_sub_norm_le s (s+v)
    rw [show s-(s+v) = -v by abel, norm_neg] at h2
    have hlo : |‖s+v‖ - ‖s‖| ≤ A := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖s+v‖ + ‖s‖)]
    calc
      _ ≤ 2*(‖s‖+A)*A := mul_le_mul (by linarith) hlo (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hprod : (‖s+v‖^2 - ‖s‖^2)*ρ ≤ 4*A^2*(‖s‖+A)^2 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_mul hd hr (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hlo := bands_tangent (sq_nonneg ‖s+w‖) (sq_nonneg ‖s‖)
    (show 2*(w*conj s).re ≤ ‖s+w‖^2 - ‖s‖^2 by linarith only [hsq w, sq_nonneg ‖w‖]) k
  have hhi := bands_remainder (sq_nonneg ‖s+v‖) (sq_nonneg ‖s‖)
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le s v).trans (add_le_add_right ha _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hA) 2) he hprod k
  have hterm := mul_le_mul_of_nonneg_left (add_pow_le (norm_nonneg s) hA (2*k))
    (show 0 ≤ ((k:ℝ)+1)*(2*k+1)*A^2 by positivity)
  have hρ : ρ = 2*((w*conj s).re + (z*conj s).re) := by
    unfold ρ v
    rw [add_mul, Complex.add_re]
  rw [hρ] at hhi
  simp only [← pow_mul] at hlo hhi
  unfold v at hhi
  unfold bandsCoeff
  linarith only [hlo, hhi, hterm]

variable {Ω : Type*} {g : ℕ → Ω → ℂ} {n i j r k : ℕ} {A : ℝ}

/-- The sum before band `i`. -/
def bandSum (g : ℕ → Ω → ℂ) (i : ℕ) (x : Ω) : ℂ := ∑ j ∈ range i, g j x

lemma bandSum_tail (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A)
    (hj : j ≤ i) (hi : i ≤ n) (x : Ω) :
    ‖bandSum g i x - bandSum g j x‖ ≤ ((i-j:ℕ):ℝ)*A := by
  unfold bandSum
  rw [← sum_Ico_eq_sub (fun a => g a x) hj]
  calc
    _ ≤ ∑ a ∈ Ico j i, ‖g a x‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Ico j i, A := sum_le_sum (fun a ha => hb a
      (lt_of_lt_of_le (mem_Ico.mp ha).2 hi) x)
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]

lemma bandSum_bound (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A) (hi : i ≤ n) (x : Ω) :
    ‖bandSum g i x‖ ≤ (i:ℝ)*A := by
  simpa only [bandSum, range_zero, sum_empty, sub_zero, Nat.sub_zero]
    using bandSum_tail hb (Nat.zero_le i) hi x

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma bandSum_measurable (hg : ∀ j < n, Measurable (g j)) (hi : i ≤ n) :
    Measurable (bandSum g i) :=
  Finset.measurable_fun_sum _ (fun j hj => hg j (lt_of_lt_of_le (mem_range.mp hj) hi))

lemma bands_integrable (hg : ∀ j < n, Measurable (g j)) (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A)
    (hi : i ≤ n) (k : ℕ) : Integrable (fun x => ‖bandSum g i x‖^(2*k)) μ := by
  have hs := bandSum_measurable hg hi
  refine (integrable_const (((i:ℝ)*A)^(2*k))).mono' (by fun_prop) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (bandSum_bound hb hi x) _

lemma bands_mixed_integrable (hg : ∀ j < n, Measurable (g j))
    (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A) (hi : i < n) (hj : j ≤ n) (k : ℕ) :
    Integrable (fun x => (g i x * conj (bandSum g j x)).re * ‖bandSum g j x‖^(2*k)) μ := by
  have hs := bandSum_measurable hg hj
  have hgi := hg i hi
  let R := (j:ℝ)*A
  refine (integrable_const (A*R*R^(2*k))).mono' (by fun_prop) (Filter.Eventually.of_forall ?_)
  intro x
  have ha := (norm_nonneg _).trans (hb i hi x)
  have hs' : ‖bandSum g j x‖ ≤ R := bandSum_bound hb hj x
  have hr := (norm_nonneg _).trans hs'
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖bandSum g j x‖^(2*k))]
  have hh : |(g i x * conj (bandSum g j x)).re| ≤ A*R := by
    refine le_trans (Complex.abs_re_le_norm _) ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hb i hi x) hs' (norm_nonneg _) ha
  exact mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hs' _) (by positivity) (by positivity)

/-- Integrated even moment of the first `i` bands. -/
def bandMoment (μ : Measure Ω) (g : ℕ → Ω → ℂ) (i k : ℕ) : ℝ :=
  ∫ x, ‖bandSum g i x‖^(2*k) ∂μ

/-- The gap costs at most `r+1` increments. After cancellation the increase
is controlled by a moment of lower order evaluated at the earlier sum. -/
lemma bands_step (hA : 0 ≤ A) (hg : ∀ j < n, Measurable (g j))
    (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A) (hi : i < n)
    (hgap : (∫ x, (g i x * conj (bandSum g (i-r) x)).re *
      ‖bandSum g (i-r) x‖^(2*k) ∂μ) = 0) :
    let R := ((r:ℝ)+1)*A
    bandMoment μ g (i+1) (k+1) ≤ bandMoment μ g i (k+1) +
      bandsCoeff k * R^2 * (bandMoment μ g (i-r) k + R^(2*k)) := by
  intro R
  let c := 2*((k:ℝ)+1)
  let d := bandsCoeff k * R^2
  have hj : i-r ≤ n := by omega
  have hleft := bands_integrable (μ := μ) hg hb (show i+1 ≤ n by omega) (k+1)
  have hprev := bands_integrable (μ := μ) hg hb hi.le (k+1)
  have hmixed := (bands_mixed_integrable (μ := μ) hg hb hi hj k).const_mul c
  have hearlier := bands_integrable (μ := μ) hg hb hj k
  have htail := hearlier.add (integrable_const (R^(2*k)))
  have hp := integral_mono hleft ((hprev.add hmixed).add (htail.const_mul d))
  unfold bandMoment
  refine le_trans (hp ?_) ?_
  · intro x
    let s := bandSum g (i-r) x
    let w := bandSum g i x - s
    have hs : s+w = bandSum g i x := by unfold w; abel
    have hs' : s+(w+g i x) = bandSum g (i+1) x := by
      rw [← add_assoc, hs]
      simp only [bandSum, sum_range_succ]
    have hv : w+g i x = bandSum g (i+1) x - bandSum g (i-r) x := by
      rw [← hs']
      change w+g i x = s + (w+g i x) - s
      abel
    have hbound : ‖w+g i x‖ ≤ R := by
      rw [hv]
      refine (bandSum_tail hb (show i-r ≤ i+1 by omega) (show i+1 ≤ n by omega) x).trans ?_
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast (show i+1-(i-r) ≤ r+1 by omega)
    have hpt := bands_increment s w (g i x) hbound k
    rw [hs, hs'] at hpt
    exact hpt
  · rw [integral_add' (hprev.add hmixed) (htail.const_mul d), integral_add' hprev hmixed,
      integral_const_mul, hgap, mul_zero, add_zero, integral_const_mul,
      integral_add' hearlier (integrable_const (R^(2*k))), integral_const, probReal_univ, one_smul]

/-- Dimensionless constants for the even moments. -/
def bandsConstant : ℕ → ℝ
  | 0 => 1
  | k+1 => bandsCoeff k * (bandsConstant k + 1)

lemma bandsConstant_nonneg (k : ℕ) : 0 ≤ bandsConstant k := by
  induction k with
  | zero => simp [bandsConstant]
  | succ k ih =>
    rw [bandsConstant]
    exact mul_nonneg (bandsCoeff_nonneg _) (by positivity)

/-- Even moments of bounded complex bands with delayed cancellation. The
gap `r` may be zero. No independence or filtration is required. -/
theorem bands_moment (hA : 0 ≤ A) (hg : ∀ j < n, Measurable (g j))
    (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A)
    (hgap : ∀ i < n, ∀ m < k, (∫ x, (g i x * conj (bandSum g (i-r) x)).re *
      ‖bandSum g (i-r) x‖^(2*m) ∂μ) = 0) :
    bandMoment μ g n k ≤ bandsConstant k * (n:ℝ)^k * (((r:ℝ)+1)*A)^(2*k) := by
  induction k generalizing n with
  | zero => simp [bandMoment, bandsConstant]
  | succ k ih =>
    let R := ((r:ℝ)+1)*A
    let E := bandsConstant (k+1) * (n:ℝ)^k * R^(2*(k+1))
    have hr : 0 ≤ R := by unfold R; positivity
    have hc := bandsConstant_nonneg k
    have hstep (i : ℕ) (hi : i < n) :
        bandMoment μ g (i+1) (k+1) ≤ bandMoment μ g i (k+1) + E := by
      have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hj : i-r ≤ n := by omega
      have hs : bandMoment μ g (i-r) k ≤ bandsConstant k * (n:ℝ)^k * R^(2*k) := by
        have hpre := ih (n := i-r) (fun j hj' => hg j (hj'.trans_le hj))
          (fun j hj' => hb j (hj'.trans_le hj))
          (fun j hj' m hm => hgap j (hj'.trans_le hj) m (by omega))
        refine hpre.trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (show ((i-r:ℕ):ℝ) ≤ n by exact_mod_cast hj) _) hc) (by positivity)
      have ht : R^(2*k) ≤ (n:ℝ)^k * R^(2*k) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
      refine (bands_step hA hg hb hi (hgap i hi k (by omega))).trans (add_le_add_right ?_ _)
      calc
        _ ≤ bandsCoeff k * R^2 * (bandsConstant k * (n:ℝ)^k * R^(2*k) +
            (n:ℝ)^k * R^(2*k)) := mul_le_mul_of_nonneg_left (add_le_add hs ht)
              (mul_nonneg (bandsCoeff_nonneg k) (sq_nonneg _))
        _ = E := by
          unfold E
          rw [bandsConstant, mul_add 2 k 1, mul_one, pow_add]
          ring
    have hsum (j : ℕ) (hj : j ≤ n) : bandMoment μ g j (k+1) ≤ (j:ℝ)*E := by
      induction j with
      | zero => simp [bandMoment, bandSum]
      | succ j ihj =>
        have hp := add_le_add_left (ihj (by omega)) E
        refine (hstep j hj).trans (hp.trans_eq ?_)
        push_cast
        ring
    refine (hsum n le_rfl).trans_eq ?_
    unfold E R
    rw [pow_succ (n:ℝ) k]
    ring

/-- The `L^(2k)` norm grows at most like the square root of the number of bands.
The constant depends only on the moment order and the gap. -/
theorem bands_norm (hk : 1 ≤ k) (hA : 0 ≤ A) (hg : ∀ j < n, Measurable (g j))
    (hb : ∀ j < n, ∀ x, ‖g j x‖ ≤ A)
    (hgap : ∀ i < n, ∀ m < k, (∫ x, (g i x * conj (bandSum g (i-r) x)).re *
      ‖bandSum g (i-r) x‖^(2*m) ∂μ) = 0) :
    (∫ x, ‖bandSum g n x‖^(2*k) ∂μ)^(((2*k:ℕ):ℝ)⁻¹) ≤
      (bandsConstant k)^(((2*k:ℕ):ℝ)⁻¹) * ((r:ℝ)+1) * Real.sqrt n * A := by
  have hp : (2*k:ℕ) ≠ 0 := by omega
  have hc := bandsConstant_nonneg k
  have hnonneg : 0 ≤ bandMoment μ g n k := integral_nonneg (fun _ => by positivity)
  have hroot (a : ℝ) (ha : 0 ≤ a) : (a^(((2*k:ℕ):ℝ)⁻¹))^(2*k) = a := by
    rw [← Real.rpow_mul_natCast ha, inv_mul_cancel₀ (by exact_mod_cast hp), Real.rpow_one]
  refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg hnonneg _) (by positivity) hp).mp ?_
  rw [hroot _ hnonneg]
  refine (bands_moment hA hg hb hgap).trans_eq ?_
  rw [mul_pow _ A, mul_pow _ A, mul_pow _ (Real.sqrt n), mul_pow _ ((r:ℝ)+1), hroot _ hc,
    pow_mul (Real.sqrt n), Real.sq_sqrt (by positivity)]
  ring

end HyperbolicCross
