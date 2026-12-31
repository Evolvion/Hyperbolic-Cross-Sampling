import HyperbolicCross.VolumeUpperBasic

/-!
# Choosing the spacing for very small exceptional sets

When the positive logarithm is large, the spacing is proportional to it.
At all other volumes the profile is comparable from below to `(H/J)^h`.
-/

open Real
noncomputable section
namespace HyperbolicCross.Volume

variable {h N : ℕ} {C b : ℝ}

/-- The dividing value of the ratio of the two logarithms. -/
def splitPoint (h : ℕ) (C : ℝ) : ℝ := 4*((h:ℝ)+1) + 8*C

lemma splitPoint_one (h : ℕ) (hc : 1 ≤ C) : 1 ≤ splitPoint h C := by
  unfold splitPoint
  linarith [(show 0 ≤ (h:ℝ) by positivity)]

/-- The selected spacing meets the absorption threshold and preserves the
required dependence on the two logarithms. -/
lemma short_spacing (hc : 1 ≤ C) (hN : 2 ≤ N) (hb : 0 < b)
    (hu : splitPoint h C * width N ≤ penalty N b) :
    ∃ s : ℕ, 1 ≤ s ∧ C*(N:ℝ)*2^((h+1)*s)*b ≤ 1/2 ∧
      1 + (Nat.log 2 N : ℝ)/s ≤
        8*((h:ℝ)+1)*(1 + (Nat.log 2 N : ℝ)/(width N + penalty N b)) := by
  let d := (h:ℝ)+1
  let u := penalty N b
  let s := ⌊u/(2*d)⌋₊
  have hc0 := zero_lt_one.trans_le hc
  have hd : 1 ≤ d := by unfold d; simp
  have hd0 := zero_lt_one.trans_le hd
  have hsum : 2*d + 4*C ≤ u := by
    have hh := mul_le_mul_of_nonneg_left (width_half N) (show 0 ≤ splitPoint h C from
      zero_le_one.trans (splitPoint_one h hc))
    have hf := hh.trans hu
    unfold splitPoint at hf
    unfold d u
    linarith only [hf]
  have hw : width N ≤ u :=
    (le_mul_of_one_le_left (width_pos N).le (splitPoint_one h hc)).trans hu
  have hu0 := (width_pos N).trans_le hw
  have hs : 1 ≤ s := Nat.le_floor (by
    rw [Nat.cast_one, one_le_div (by positivity)]
    linarith only [hsum,hc])
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs0 := zero_lt_one.trans_le hs1
  have hsmall : (s:ℝ)*(2*d) ≤ u :=
    (le_div_iff₀ (by positivity : 0 < 2*d)).mp (Nat.floor_le (by positivity))
  have hlarge : u ≤ 4*d*s := by
    have hh : u/(2*d) ≤ 2*(s:ℝ) := by
      have hh' : u/(2*d) < (s:ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [hh',hs1]
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*d)).mp hh]
  refine ⟨s,hs,?_,?_⟩
  · have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog : u = -log ((N:ℝ)*b) := by
      unfold u penalty at hu0 ⊢
      have hp := (lt_max_iff.mp hu0).resolve_left (lt_irrefl _)
      rw [max_eq_right hp.le, one_div, log_inv]
    have htwo : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have hcost : 2*C*2^((h+1)*s)*((N:ℝ)*b) ≤ 1 := by
      apply (log_nonpos_iff (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, ← neg_eq_iff_eq_neg.mpr hlog]
      push_cast
      change log (2*C) + d*(s:ℝ)*log 2 + -u ≤ 0
      linarith only [hsum,hsmall, hd, log_le_sub_one_of_pos (by positivity : 0 < 2*C),
        mul_le_mul_of_nonneg_left htwo (show 0 ≤ d*s by positivity)]
    linarith only [hcost]
  · have hp : (Nat.log 2 N : ℝ)/s ≤
        8*d*((Nat.log 2 N : ℝ)/(width N + u)) := by
      have hv : 0 < width N + u := add_pos (width_pos N) hu0
      rw [← mul_div_assoc, div_le_div_iff₀ hs0 hv]
      have hden : width N + u ≤ 8*d*s := by linarith only [hw,hlarge]
      linarith only [mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]
    change 1 + (Nat.log 2 N : ℝ)/s ≤ 8*d*(1 + (Nat.log 2 N : ℝ)/(width N + u))
    linarith only [hp,hd]

/-- At the smallest volumes, the direct construction gives the profile bound. -/
theorem Short.profile_bound (hshort : Short h C) (hc : 1 ≤ C) (hN : 2 ≤ N)
    (hb : 0 < b) (hu : splitPoint h C * width N ≤ penalty N b) :
    Controls (Fin (h+1)) N b (C*(8*((h:ℝ)+1))^h * profile h N b) := by
  obtain ⟨s,hs,hbudget,hscale⟩ := short_spacing hc hN hb hu
  refine (hshort N hN b hb s hs hbudget).raise ?_
  rw [profile_eq, mul_assoc C, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale _) (by linarith)

/-- In the complementary range the local estimates need only give `(H/J)^h`. -/
lemma height_profile (hc : 1 ≤ C) (hN : 2 ≤ N)
    (hu : penalty N b ≤ splitPoint h C * width N) :
    (height N/width N)^h ≤ (2*(1+splitPoint h C))^h * profile h N b := by
  let L := (Nat.log 2 N : ℝ)
  let T := splitPoint h C
  have hL : 1 ≤ L := by
    have hh : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN)
    unfold L
    exact_mod_cast hh
  have hT : 1 ≤ T := splitPoint_one h hc
  have hj := width_pos N
  have hH := height_one N
  have hp := penalty_nonneg N b
  have hr : height N/width N ≤ 2*(1+T)*(L/(width N + penalty N b)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hj (by positivity)]
    have hlarge : height N ≤ 2*L := by change 1+L ≤ 2*L; linarith only [hL]
    have hsmall : width N + penalty N b ≤ (1+T)*width N := by
      unfold T
      linarith only [hu]
    exact (mul_le_mul hlarge hsmall (by positivity) (by linarith only [hL])).trans_eq (by ring)
  rw [profile_eq, ← mul_pow]
  apply pow_le_pow_left₀ (div_nonneg (by linarith) hj.le)
  change height N/width N ≤ 2*(1+T)*(1 + L/(width N + penalty N b))
  linarith only [hr,hT]

end HyperbolicCross.Volume
