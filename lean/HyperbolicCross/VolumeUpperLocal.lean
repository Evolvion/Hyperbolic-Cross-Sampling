import HyperbolicCross.VolumeUpperScales

/-!
# The exceptional-volume estimate through the logarithmic transition

Use a fixed small multiple of `J/N`. Once the bandwidth is large the two
local inequalities close by absorption. For the bounded set of lower levels
the cruder estimate gives a constant independent of the exceptional volume.
-/

open Filter Real
noncomputable section
namespace HyperbolicCross.Volume

variable {h N : ℕ} {C F G b : ℝ}

/-- The transition constant is fixed independently of the bandwidth. -/
def transition (h : ℕ) (C : ℝ) : ℝ :=
  min (cutoff h) (1/(16^(h+1)*(32*(C+1))))

lemma transition_pos (h : ℕ) (hc : 1 ≤ C) : 0 < transition h C := by
  have hc' := zero_lt_one.trans_le hc
  exact lt_min (cutoff_pos h) (by positivity)

lemma transition_le (h : ℕ) (C : ℝ) : transition h C ≤ cutoff h := min_le_left _ _

lemma small_volume (hc : 1 ≤ C) (hN : 2 ≤ N)
    (hsmall : (N:ℝ)*b ≤ transition h C * width N) :
    b ≤ cutoff h ∧ load h N b ≤ 1 + width N / (32*(C+1)) ∧ (N:ℝ)*b ≤ height N := by
  have hp := transition_pos h hc
  have ht := transition_le h C
  have hc0 := zero_lt_one.trans_le hc
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_comm (N:ℝ) (cutoff h)]
    exact hsmall.trans (mul_le_mul ht (width_le hN) (width_pos N).le (cutoff_pos h).le)
  · unfold load
    rw [mul_assoc (16^(h+1):ℝ)]
    apply add_le_add_right
    calc
      _ ≤ 16^(h+1) * (1/(16^(h+1)*(32*(C+1))) * width N) :=
        mul_le_mul_of_nonneg_left (hsmall.trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (width_pos N).le)) (by positivity)
      _ = _ := by field_simp
  · exact hsmall.trans ((mul_le_of_le_one_left (width_pos N).le
      (ht.trans (cutoff_lt h).le)).trans (width_height N))

/-- The two local inequalities imply a single normalized bound for all levels
above one fixed threshold. -/
theorem Local.large_levels (hloc : Local h C) (hh : 1 ≤ h) (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∃ L₀ : ℕ, ∀ N : ℕ, 2 ≤ N → L₀ ≤ Nat.log 2 N →
      ∀ b : ℝ, 0 < b → (N:ℝ)*b ≤ transition h C * width N →
        Controls (Fin (h+1)) N b (D*(height N/width N)^h) := by
  obtain ⟨D,hD,ha⟩ := volume_absorption hh hc
  obtain ⟨L₀,hlarge⟩ := eventually_atTop.mp ha
  refine ⟨D,hD,L₀,?_⟩
  intro N hN hL b hb hsmall
  obtain ⟨hb',hload,_⟩ := small_volume hc hN hsmall
  refine controls_of_normalized (hb'.trans_lt (cutoff_lt h)) ?_
  intro f hf E hE he hgood x
  let s := max 1 ⌊log (height N) / (64*((h:ℝ)+1)*log 2)⌋₊
  let lam := (height N)^(-(1:ℝ)/2)
  have hlam : 0 < lam := rpow_pos_of_pos (zero_lt_one.trans_le (height_one N)) _
  have hlam' : lam ≤ 1 := rpow_le_one_of_one_le_of_nonpos (height_one N) (by norm_num)
  obtain ⟨M,U,hM,hU,hx,hu,hm⟩ := hloc N hN b hb hb' s (le_max_left _ _)
    lam hlam hlam' f hf E hE he hgood
  refine (hx x).trans ?_
  have h := hlarge _ hL (load h N b) M U hload hM hU hu
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h hm

/-- The crude estimate covers the finitely many levels left by absorption. -/
theorem Local.uniform (hloc : Local h C) (hcrude : Crude h G)
    (hh : 1 ≤ h) (hc : 1 ≤ C) (hg : 1 ≤ G) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b →
      (N:ℝ)*b ≤ transition h C * width N →
        Controls (Fin (h+1)) N b (D*(height N/width N)^h) := by
  obtain ⟨D,hD,L₀,hlarge⟩ := hloc.large_levels hh hc
  let R := 1 + (L₀:ℝ)
  let K := G*R^h * exp (G*R)
  have hg0 := zero_lt_one.trans_le hg
  have hk : 0 < K := by unfold K R; positivity
  refine ⟨max D K, hD.trans_le (le_max_left _ _), ?_⟩
  intro N hN b hb hsmall
  have hn := zero_lt_one.trans_le (height_one N)
  have hj := width_pos N
  have hratio := (one_le_div hj).mpr (width_height N)
  rcases le_or_gt L₀ (Nat.log 2 N) with hL|hL
  · exact (hlarge N hN hL b hb hsmall).raise
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · obtain ⟨hb',_,hnb⟩ := small_volume hc hN hsmall
    have hr : height N ≤ R := add_le_add_right (by exact_mod_cast hL.le) _
    refine (hcrude N hN b hb hb').raise ?_
    have he : G*(N:ℝ)*b ≤ G*R := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hnb.trans hr) hg0.le
    calc
      _ ≤ K := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hr _) hg0.le)
        (exp_le_exp.mpr he) (exp_pos _).le
        (by unfold R; positivity)
      _ ≤ max D K := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (hk.le.trans (le_max_right _ _)) (one_le_pow₀ hratio)

/-- Through a positive multiple of `J/N`, the full profile governs the loss.
The three analytic bounds may have different constants. -/
theorem profile_upper (hh : 1 ≤ h) (hf : 1 ≤ F) (hg : 1 ≤ G) (hc : 1 ≤ C)
    (hshort : Short h F) (hcrude : Crude h G) (hloc : Local h C) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, 0 < b →
      (N:ℝ)*b ≤ transition h C * width N →
        Controls (Fin (h+1)) N b (D * profile h N b) := by
  obtain ⟨D,hD,hbound⟩ := hloc.uniform hcrude hh hc hg
  let K := F*(8*((h:ℝ)+1))^h
  let R := D*(2*(1+splitPoint h F))^h
  have hf0 := zero_lt_one.trans_le hf
  have hk : 0 < K := by unfold K; positivity
  refine ⟨max K R, hk.trans_le (le_max_left _ _), ?_⟩
  intro N hN b hb hsmall
  have hp := zero_le_one.trans (profile_one h N b)
  rcases le_total (splitPoint h F * width N) (penalty N b) with hu|hu
  · exact (hshort.profile_bound hf hN hb hu).raise
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · refine (hbound N hN b hb hsmall).raise ?_
    calc
      _ ≤ D*((2*(1+splitPoint h F))^h*profile h N b) :=
        mul_le_mul_of_nonneg_left (height_profile hf hN hu) hD.le
      _ = R * profile h N b := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp

end HyperbolicCross.Volume
