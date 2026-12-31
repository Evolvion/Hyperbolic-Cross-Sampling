import HyperbolicCross.KernelFine
import HyperbolicCross.Greedy
import HyperbolicCross.LocalDefs

/-!
# Applying the removal lemma to every translate and shape

Only the residual set is tested. The discarded part is charged once,
simultaneously for all continuous functions.
-/

open MeasureTheory Real Finset

noncomputable section
namespace HyperbolicCross.Kernel

variable {h N : ℕ} {S E : Set (Domain h)} {f : Domain h → ℂ}
variable {b l M : ℝ}

def uniformLocal (h N : ℕ) (f : Domain h → ℂ) (U : ℝ) : Prop :=
  ∀ a ∈ region h N, ∀ z, localNorm (64*(h+1)) a z f ≤ U

theorem load_ge (h N : ℕ) (hb : 0 ≤ b) : 1 ≤ Volume.load h N b := by
  unfold Volume.load
  exact le_add_of_nonneg_right (by positivity)

theorem load_mul (h N : ℕ) (hb : 0 ≤ b) : N*b ≤ Volume.load h N b := by
  unfold Volume.load
  apply le_add_of_nonneg_of_le zero_le_one
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg N)
    (one_le_pow₀ (by norm_num))) hb

theorem load_depth (h : ℕ) (hN : 1 ≤ N) (hb : 0 ≤ b) :
    (2:ℝ)^(4*depth (h+1) N 4) * b ≤ Volume.load h N b := by
  have hh : (2:ℝ)^(4*depth (h+1) N 4) ≤ N * 2^((h+1)*4) := by
    exact_mod_cast depth_upper hN (h+1) 4
  rw [Nat.mul_comm (h+1) 4, pow_mul (2:ℝ) 4 (h+1)] at hh
  norm_num only [show (2:ℝ)^4 = 16 by norm_num] at hh
  rw [mul_comm (N:ℝ)] at hh
  exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_right hh hb)

theorem select_region (hN : 1 ≤ N) (hl : 0 < l) (hE : MeasurableSet E)
    (he : (μ h).real E ≤ b) :
    ∃ S : Set (Domain h), MeasurableSet S ∧ S ⊆ E ∧
      (∀ j ∈ region h N, ∀ z, scale j * (∫ y in S, bump j z y ^ 4 ∂μ h) ≤ l) ∧
      ∀ (v : Domain h → ℂ), Continuous v → ∀ U, uniformLocal h N v U →
        massOn (E \ S) v ≤ √((2*b/l)*(2*Volume.load h N b/l)^(1/4:ℝ)*U^2) := by
  let I := {a // a ∈ region h N} × Domain h
  let p (i : I) := bump i.1.val i.2
  let m (i : I) := scale i.1.val
  let D := (2:ℝ)^(4*depth (h+1) N 4)
  have hd (i : I) : m i ≤ D := pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left 4 (mem_simplex.mp i.1.property))
  have hb : 0 ≤ b := measureReal_nonneg.trans he
  have ha := zero_lt_one.trans_le (load_ge h N hb)
  have hs : D * (μ h).real E ≤ Volume.load h N b := by
    exact (mul_le_mul_of_nonneg_left he (by unfold D; positivity)).trans (load_depth h hN hb)
  obtain ⟨S,hS,hsub,hsmall,hdense⟩ := Greedy.greedy_moment (X := ℂ) (p := p) (M := m)
    (fun _ => (bump_continuous _ _).measurable) (fun _ _ => bump_nonneg _ _ _)
    (fun _ _ => bump_le_one _ _ _) (fun _ => scale_pos _) hd
    (fun _ => bump_normalized _ _) ha hl hE hs
  refine ⟨S,hS,hsub,fun j hj z => hsmall (⟨j,hj⟩,z),?_⟩
  intro v hv U hu
  have hw (i : I) : m i * (∫ x, p i x * ‖v x‖^(64*(h+1)) ∂μ h) ≤ U^(64*(h+1)) := by
    rw [← localNorm_weighted (by omega : 1 ≤ 64*(h+1))]
    exact pow_le_pow_left₀ (localNorm_nonneg _ _ _ _) (hu _ i.1.property i.2) _
  have hot := hdense (64*(h+1)) (Even.mul_right (by decide : Even 64) _) (by omega) v
    (hv.memLp_of_hasCompactSupport (.of_compactSpace _)) U hw
  apply sqrt_le_sqrt (hot.trans ?_)
  gcongr

end HyperbolicCross.Kernel
