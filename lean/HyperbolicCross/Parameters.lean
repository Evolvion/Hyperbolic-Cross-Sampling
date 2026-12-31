import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
Choose numerical values of the three integer parameters of the finite
obstruction. Only natural-number logarithms are used for their selection.
All final bounds use real natural logarithms and explicit constants.
-/

namespace HyperbolicCross

/-- The family of finite estimates to which the parameter choice applies. -/
def FiniteBounds (h N m : ℕ) (B : ℝ) : Prop :=
  ∀ L t K : ℕ, 1 ≤ t → 2*t*h*K ≤ L → 2^L * 2^(h+1) ≤ N →
    ((K:ℝ)+1)^h ≤ B*(1 + (m:ℝ)*((2:ℝ)^L)⁻¹*(5^h*((2:ℝ)^t)⁻¹))

/-- The maximal dyadic level after reserving one bit per coordinate. -/
lemma level_choice {h N : ℕ} (hN : 2^(2*(h+1)) ≤ N) :
    let L := Nat.log 2 N - (h+1)
    2^L * 2^(h+1) ≤ N ∧ N < 2^(L+h+2) ∧ Real.log N ≤ 3*(L:ℝ) := by
  intro L
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hp := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have he : L + (h+1) = Nat.log 2 N := by unfold L; omega
  have hhigh : N < 2^(L+h+2) := by
    rw [show L+h+2 = (Nat.log 2 N).succ by omega]
    exact Nat.lt_pow_succ_log_self (by decide) N
  refine ⟨?_, hhigh, ?_⟩
  · rw [← pow_add, he]
    exact Nat.pow_log_le_self _ hn.ne'
  · have hlog := Real.log_le_log (show (0:ℝ) < N by positivity)
      (show (N:ℝ) ≤ (2:ℝ)^(L+h+2) by exact_mod_cast hhigh.le)
    rw [Real.log_pow] at hlog
    have hu : L+h+2 ≤ 3*L := by omega
    calc
      Real.log N ≤ ((L+h+2:ℕ):ℝ)*Real.log 2 := hlog
      _ ≤ ((L+h+2:ℕ):ℝ)*1 := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ ≤ 3*(L:ℝ) := by rw [mul_one]; exact_mod_cast hu

/-- The dyadic grid spacing controls the total cost of sampled overlaps. -/
lemma spacing_choice {h N m L : ℕ} (hn : 0 < N) (hm : N ≤ m) (hhigh : N < 2^(L+h+2)) :
    let t := 4*h+3+Nat.log 2 (m/N)
    1 ≤ t ∧ (m:ℝ)*((2:ℝ)^L)⁻¹*(5^h*((2:ℝ)^t)⁻¹) ≤ 1 ∧
      (t:ℝ) ≤ (4*(h:ℝ)+3)*(1+Real.log ((m:ℝ)/N)) := by
  intro t
  let s := Nat.log 2 (m/N)
  have he : t = 4*h+3+s := rfl
  refine ⟨by omega, ?_, ?_⟩
  · have htop : m < 2^(s+1)*N :=
      (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_pow_succ_log_self (by decide) _)
    have hcost : m*5^h ≤ 2^L*2^t := by
      calc
        m*5^h ≤ (2^(s+1)*2^(L+h+2))*(2^3)^h :=
          Nat.mul_le_mul (htop.le.trans (Nat.mul_le_mul_left _ hhigh.le))
            (Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) h)
        _ = 2^L*2^t := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega
    have hcost' : (m:ℝ)*5^h ≤ (2:ℝ)^L*2^t := by exact_mod_cast hcost
    calc
      (m:ℝ)*((2:ℝ)^L)⁻¹*(5^h*((2:ℝ)^t)⁻¹) =
          ((m:ℝ)*5^h)*((2:ℝ)^L*2^t)⁻¹ := by rw [mul_inv]; ring
      _ ≤ 1 := mul_inv_le_one_of_le₀ hcost' (by positivity)
  · have hpos : 1 ≤ m/N := (Nat.one_le_div_iff hn).mpr hm
    have hp : (2:ℝ)^s ≤ (m:ℝ)/N :=
      le_trans (show (2:ℝ)^s ≤ ((m/N:ℕ):ℝ) by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)) Nat.cast_div_le
    have hlog := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hlog
    have hs : (s:ℝ) ≤ 2*Real.log ((m:ℝ)/N) := by
      have ht : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ s by positivity)]
    have hr : 0 ≤ Real.log ((m:ℝ)/N) := by linarith [(show (0:ℝ) ≤ s by positivity)]
    rw [he]
    push_cast
    linarith [mul_nonneg (show (0:ℝ) ≤ h by positivity) hr]

/-- Turning the three integer parameters into a uniform real-logarithm bound. -/
theorem sampling_log {h N m : ℕ} {B : ℝ} (hh : 1 ≤ h) (hN : 2^(2*(h+1)) ≤ N)
    (hm : N ≤ m) (hB : 0 ≤ B) (hf : FiniteBounds h N m B) :
    (1+Real.log N / (1+Real.log ((m:ℝ)/N)))^h ≤ 2*(43*(h:ℝ)^2)^h*B := by
  let L := Nat.log 2 N - (h+1)
  let t := 4*h+3+Nat.log 2 (m/N)
  let K := L / (2*t*h)
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨hl,hu,hlog⟩ := level_choice hN
  obtain ⟨ht,hc,hspace⟩ := spacing_choice hn hm hu
  have hs : 2*t*h*K ≤ L := Nat.mul_div_le _ _
  have hcount : ((K:ℝ)+1)^h ≤ 2*B := by
    refine le_trans (hf L t K ht hs hl) ?_
    rw [mul_comm 2 B]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc]) hB
  have hK : (L:ℝ) ≤ 2*(t:ℝ)*h*((K:ℝ)+1) := by
    have hu' : L ≤ 2*t*h*(K+1) :=
      (Nat.lt_mul_div_succ L (show 0 < 2*t*h by positivity)).le
    exact_mod_cast hu'
  let r := Real.log ((m:ℝ)/N)
  have hr : 0 ≤ r := Real.log_nonneg ((one_le_div (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast hm))
  have hr1 : 0 < 1+r := by positivity
  have hr2 : Real.log N / (1+r) ≤ 6*(4*(h:ℝ)+3)*h*((K:ℝ)+1) := by
    rw [div_le_iff₀ hr1]
    calc
      Real.log N ≤ 3*(L:ℝ) := hlog
      _ ≤ 6*(t:ℝ)*h*((K:ℝ)+1) := by linarith only [hK]
      _ ≤ 6*((4*(h:ℝ)+3)*(1+r))*h*((K:ℝ)+1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hspace (by norm_num)) (by positivity)) (by positivity)
      _ = 6*(4*(h:ℝ)+3)*h*((K:ℝ)+1)*(1+r) := by ring
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have htop : 1 + Real.log N / (1+r) ≤ 43*(h:ℝ)^2*((K:ℝ)+1) := by
    have hq : 1 + 6*(4*(h:ℝ)+3)*h ≤ 43*(h:ℝ)^2 := by
      nlinarith only [hh', mul_le_mul_of_nonneg_left hh' (show (0:ℝ) ≤ h by positivity)]
    linarith only [hr2, (show (0:ℝ) ≤ K by positivity),
      mul_le_mul_of_nonneg_right hq (show (0:ℝ) ≤ (K:ℝ)+1 by positivity)]
  have hlog0 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from hn))
  refine le_trans (pow_le_pow_left₀ (by positivity) htop h) ?_
  rw [mul_pow]
  calc
    _ ≤ (43*(h:ℝ)^2)^h*(2*B) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

/-- At a budget of at most N^(1+η), the required amplification grows as
η^(-h) from below, with no dependence on η in the comparison constant. -/
theorem sampling_power {h N m : ℕ} {B η : ℝ} (hh : 1 ≤ h) (hN : 2^(2*(h+1)) ≤ N)
    (hm : N ≤ m) (hB : 0 ≤ B) (hf : FiniteBounds h N m B)
    (hη : 0 < η) (hlarge : 1 ≤ η * Real.log N)
    (hbudget : (m:ℝ) ≤ (N:ℝ)^(1+η)) :
    (η⁻¹)^h ≤ 2*(86*(h:ℝ)^2)^h*B := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hp : (0:ℝ) < N := by positivity
  have hmp : (0:ℝ) < m := hp.trans_le (by exact_mod_cast hm)
  have hr : 0 ≤ Real.log ((m:ℝ)/N) :=
    Real.log_nonneg ((one_le_div hp).mpr (by exact_mod_cast hm))
  have hratio : 1 + Real.log ((m:ℝ)/N) ≤ 2*η*Real.log N := by
    have hcap := Real.log_le_log hmp hbudget
    rw [Real.log_rpow hp] at hcap
    rw [Real.log_div hmp.ne' hp.ne']
    linarith only [hcap,hlarge]
  have hcomp : η⁻¹ ≤ 2 * (1+Real.log N / (1+Real.log ((m:ℝ)/N))) := by
    rw [inv_le_iff_one_le_mul₀ hη]
    have hr1 : 0 < 1+Real.log ((m:ℝ)/N) := by positivity
    have aux := (le_div_iff₀ hr1).mpr
      (show 1*(1+Real.log ((m:ℝ)/N)) ≤ 2*η*Real.log N by linarith only [hratio])
    rw [mul_div_assoc] at aux
    linarith only [aux,hη]
  refine le_trans (pow_le_pow_left₀ (by positivity) hcomp h) ?_
  rw [mul_pow]
  calc
    _ ≤ 2^h * (2*(43*(h:ℝ)^2)^h*B) :=
      mul_le_mul_of_nonneg_left (sampling_log hh hN hm hB hf) (by positivity)
    _ = _ := by
      rw [show 86*(h:ℝ)^2 = 2*(43*(h:ℝ)^2) by ring,
          mul_pow (2:ℝ) (43*(h:ℝ)^2)]
      ring

end HyperbolicCross
