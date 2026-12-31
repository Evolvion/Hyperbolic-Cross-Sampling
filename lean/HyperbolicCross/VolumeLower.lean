import HyperbolicCross.Lower

/-!
The variable exceptional-volume lower bound uses the whole shape grid at a
spacing chosen from the bandwidth and the allowed mass. The spacing pays for
both the number of grid points and the total size of the pairwise overlaps.
-/

open Real

namespace HyperbolicCross

/-- At the chosen spacing there is room to absorb the overlap factor `5^h`
into the grid count. The remaining grid side length controls the loss. -/
lemma volume_grid {h n : ℕ} {u : ℝ} (hh : 1 ≤ h) (hn : 2*(h+1) ≤ n) (hu : 0 ≤ u) :
    let R := log (2+(n:ℝ)) + u
    let L := n - (h+1)
    let t := ⌈3*(h:ℝ)*R/2⌉₊ + h+2
    let K := L / (2*t*h)
    0 < R ∧ 1 ≤ t ∧ 2*t*h*K ≤ L ∧ 5*(K+1) ≤ 2+n ∧
      1+(n:ℝ)/R ≤ 8*(h:ℝ)^2*((K:ℝ)+1) := by
  intro R L t K
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hlog : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
  have hR : 4/3 ≤ R := by
    have hm := log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ 2+n by
        have : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
        linarith)
    rw [log_pow] at hm
    norm_num at hm
    unfold R
    linarith only [hm, hlog, hu]
  have hr : 0 < R := by linarith
  have ht : 5 ≤ t := by
    have ha : 2 ≤ 3*(h:ℝ)*R/2 := by
      linarith only [hR, mul_le_mul_of_nonneg_right hh' hr.le]
    have hb : 2 ≤ ⌈3*(h:ℝ)*R/2⌉₊ := by exact_mod_cast ha.trans (Nat.le_ceil _)
    unfold t
    omega
  have hL : 2*t*h*K ≤ L := Nat.mul_div_le _ _
  refine ⟨hr, by omega, hL, ?_, ?_⟩
  · by_cases hk : K = 0
    · omega
    · have hp : 10 ≤ 2*t*h := le_trans (show 10 ≤ 2*t by omega) (Nat.le_mul_of_pos_right _ hh)
      have : 10*K ≤ L := (Nat.mul_le_mul_right _ hp).trans hL
      unfold L at *
      omega
  · have hhh : 1 ≤ (h:ℝ)^2 := one_le_pow₀ hh'
    have hK : 1 ≤ (K:ℝ)+1 := by simp
    have hbig : 1 ≤ (h:ℝ)^2*((K:ℝ)+1) := one_le_mul_of_one_le_of_one_le hhh hK
    by_cases hn' : 10 ≤ n
    · have hR' : 7/3 ≤ R := by
        have hn10 : (10:ℝ) ≤ n := by exact_mod_cast hn'
        have hm := log_le_log (by norm_num : (0:ℝ) < 2^7)
          (show (2:ℝ)^7 ≤ (2+n)^2 by nlinarith only [hn10])
        rw [log_pow, log_pow] at hm
        norm_num at hm
        unfold R
        linarith only [hm, hlog, hu]
      have hcap : (t:ℝ) ≤ 45/14*(h:ℝ)*R := by
        have hb := Nat.ceil_lt_add_one (show 0 ≤ 3*(h:ℝ)*R/2 by positivity)
        unfold t
        push_cast
        linarith only [hb, hh', mul_le_mul_of_nonneg_left hR' (show (0:ℝ) ≤ h by positivity)]
      have hfloor : n ≤ 2*t*h*(K+1)+h := by
        have hw : L < 2*t*h*(K+1) := Nat.lt_mul_div_succ L (by positivity)
        unfold L at hw
        omega
      have hfloor' : (n:ℝ) ≤ 2*(t:ℝ)*h*((K:ℝ)+1)+h := by exact_mod_cast hfloor
      have hhK : (h:ℝ) ≤ (h:ℝ)^2*((K:ℝ)+1) :=
        (le_self_pow₀ hh' (by decide : (2:ℕ) ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) hK)
      have htop : (n:ℝ)/R ≤ 7*(h:ℝ)^2*((K:ℝ)+1) := by
        rw [div_le_iff₀ hr]
        linarith only [hfloor', mul_le_mul_of_nonneg_right hcap
          (show (0:ℝ) ≤ (h:ℝ)*((K:ℝ)+1) by positivity), hhK,
          mul_le_mul_of_nonneg_left hR' (show (0:ℝ) ≤ (h:ℝ)^2*((K:ℝ)+1) by positivity)]
      linarith only [hbig, htop]
    · have hn9 : (n:ℝ) ≤ 9 := by exact_mod_cast (show n ≤ 9 by omega)
      have htop : (n:ℝ)/R ≤ 7 := (div_le_iff₀ hr).mpr (by linarith only [hR, hn9])
      linarith only [hbig, htop]

/-- The selected spacing keeps the entire exceptional volume within budget. -/
lemma volume_mass {h n K L t N : ℕ} {b : ℝ} (hh : 1 ≤ h) (hb : 0 < b) (hn : 0 < N)
    (hu : N < 2^(L+h+2)) (hK : 5*(K+1) ≤ 2+n)
    (ht : 3*(h:ℝ)*(log (2+(n:ℝ)) + max 0 (log (1/((N:ℝ)*b))))/2 + h+2 ≤ t) :
    ((K:ℝ)+1)^h * (((2:ℝ)^L)⁻¹ * (5^h * ((2:ℝ)^t)⁻¹)) ≤ b := by
  let u := max 0 (log (1/((N:ℝ)*b)))
  let R := log (2+(n:ℝ)) + u
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : log (1/((N:ℝ)*b)) ≤ u := le_max_right _ _
  rw [log_div (by norm_num) (by positivity), log_one,
    log_mul (by positivity) (by positivity)] at hu1
  have hR : 0 ≤ R := add_nonneg (log_nonneg (by linarith [(show (0:ℝ) ≤ n by positivity)])) hu0
  have hlogK := log_le_log (by positivity : 0 < 5*((K:ℝ)+1))
    (show 5*((K:ℝ)+1) ≤ 2+n by exact_mod_cast hK)
  rw [log_mul (by norm_num) (by positivity)] at hlogK
  have hlogN := log_le_log (show (0:ℝ) < N by positivity)
    (show (N:ℝ) ≤ (2:ℝ)^(L+h+2) by exact_mod_cast hu.le)
  rw [log_pow] at hlogN
  push_cast at hlogN
  have hlog : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
  have hspace : (h:ℝ)*R + ((h:ℝ)+2)*log 2 ≤ (t:ℝ)*log 2 := by
    change 3*(h:ℝ)*R/2+h+2 ≤ t at ht
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ log 2 by linarith),
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ (h:ℝ)*R by positivity)]
  apply (log_le_log_iff (by positivity) hb).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_inv, log_inv, log_pow, log_pow, log_pow, log_pow]
  unfold R at hspace
  linarith only [hspace, hlogN, hu1, mul_le_mul_of_nonneg_right hh' hu0,
    mul_le_mul_of_nonneg_left hlogK (show (0:ℝ) ≤ h by positivity)]

/-- The full missing-volume obstruction, with a constant uniform in the allowed
mass and bandwidth. The bandwidth level is dyadic and the denominator uses
natural logarithms. -/
theorem volume_lower {h N : ℕ} {b B : ℝ} (hh : 1 ≤ h) (hN : 2^(2*(h+1)) ≤ N)
    (hb : 0 < b) (hC : Controls (Axes h) N b B) :
    (1 + (Nat.log 2 N : ℝ) / (Real.log (2 + (Nat.log 2 N : ℝ)) +
      max 0 (Real.log (1/((N:ℝ)*b)))))^h ≤ 2*(8*(h:ℝ)^2)^h*B := by
  let n := Nat.log 2 N
  let u := max 0 (log (1/((N:ℝ)*b)))
  let R := log (2+(n:ℝ)) + u
  let L := n - (h+1)
  let t := ⌈3*(h:ℝ)*R/2⌉₊ + h+2
  let K := L / (2*t*h)
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hn' : 2*(h+1) ≤ n := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hu0 : 0 ≤ u := le_max_left _ _
  obtain ⟨hl,hu,_⟩ := level_choice hN
  obtain ⟨hr,ht,hL,hK,hcomp⟩ := volume_grid hh hn' hu0
  have hspace : 3*(h:ℝ)*R/2 + h+2 ≤ t := by
    unfold t
    push_cast
    linarith only [Nat.le_ceil (3*(h:ℝ)*R/2)]
  have hcount : ((K:ℝ)+1)^h ≤ 2*B :=
    hC.finite_bound ht hL hl (volume_mass hh hb hn hu hK hspace)
  refine le_trans (pow_le_pow_left₀ (by positivity) hcomp h) ?_
  rw [mul_pow]
  calc
    _ ≤ (8*(h:ℝ)^2)^h*(2*B) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

end HyperbolicCross
