import HyperbolicCross.KernelSelection
import HyperbolicCross.LocalGain
import HyperbolicCross.LocalSparse

/-!
# The supremum over all local measures

The shape and centre vary independently. The removal set is chosen before
the test function, and each local estimate holds at the supremum itself.
-/

open MeasureTheory Real Finset

noncomputable section
namespace HyperbolicCross.Kernel

variable {h N s : ℕ} {S E : Set (Domain h)} {f : Domain h → ℂ}
  {l b U : ℝ}

/-- The global maximum, defined via the real supremum. -/
def supAbs (f : Domain h → ℂ) : ℝ := ⨆ x, ‖f x‖

theorem supAbs_spec (hf : Continuous f) :
    (∃ x, ‖f x‖ = supAbs f) ∧ (∀ x, ‖f x‖ ≤ supAbs f) ∧ 0 ≤ supAbs f := by
  obtain ⟨x, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  have ha (y) : ‖f y‖ ≤ ‖f x‖ := hm (Set.mem_univ _)
  have he : ‖f x‖ = supAbs f :=
    le_antisymm (le_ciSup (f := fun y => ‖f y‖) ⟨_,Set.forall_mem_range.mpr ha⟩ x)
      (ciSup_le ha)
  exact ⟨⟨x, he⟩, fun y => (ha y).trans_eq he, (norm_nonneg _).trans_eq he⟩

def localValues (N : ℕ) (f : Domain h → ℂ) : Set ℝ :=
  {u | ∃ a ∈ region h N, ∃ z, localNorm (64*(h+1)) a z f = u}

/-- The quantity U of the local estimates. -/
def supLocal (N : ℕ) (f : Domain h → ℂ) : ℝ := sSup (localValues N f)

theorem localValues_nonempty (N : ℕ) (f : Domain h → ℂ) : (localValues N f).Nonempty :=
  ⟨_, 0, mem_simplex.mpr (by simp), 0, rfl⟩

theorem supLocal_le (hu : uniformLocal h N f U) : supLocal N f ≤ U := by
  refine csSup_le (localValues_nonempty N f) ?_
  rintro _ ⟨a, ha, z, rfl⟩
  exact hu a ha z

theorem supLocal_spec (N : ℕ) (hf : Continuous f) :
    uniformLocal h N f (supLocal N f) ∧ 0 ≤ supLocal N f := by
  obtain ⟨_, hm, hM⟩ := supAbs_spec hf
  have hb : BddAbove (localValues N f) := by
    refine ⟨supAbs f, ?_⟩
    rintro _ ⟨a, _, z, rfl⟩
    exact localNorm_le (by omega) a z hM hf hm
  have hu : uniformLocal h N f (supLocal N f) :=
    fun a ha z => le_csSup hb ⟨a, ha, z, rfl⟩
  exact ⟨hu, (localNorm_nonneg _ _ _ _).trans (hu 0 (mem_simplex.mpr (by simp)) 0)⟩

/-- Lemma 9 for either choice of fine kernel. -/
theorem gain_sup (hh : 1 ≤ h) (w : Bool) (hf : Integrable f (μ h))
    (hb : ∀ᵐ x ∂μ h, ‖f x‖ ≤ 1) (N : ℕ) :
    supLocal N (fine h N w f) ≤ gainConstant h * Volume.height N ^ ((h:ℝ)-1/2) :=
  supLocal_le (fun _ ha z => local_gain hh w hf hb ha z)

/-- The coarse bound evaluated at the actual maximum. -/
theorem split_sup (hh : 1 ≤ h) (hN : 2 ≤ N) (hs : 1 ≤ s) (hb : 0 < b)
    (hf : f ∈ crossSpace (Fin (h+1)) N)
    (hE : MeasurableSet E) (he : (μ h).real E ≤ b)
    (hobs : ∀ᵐ x ∂μ h, x ∉ E → ‖f x‖ ≤ 1) :
    supAbs f ≤ normConstant (h+1) * (1+(Nat.log 2 N:ℝ)/s)^h +
      coarseConstant h * Volume.load h N b * 2^((h+1)*s) *
        Volume.height N^((h:ℝ)/(32*((h:ℝ)+1))) * supLocal N f := by
  have hc := Energy.cross_continuous hf
  obtain ⟨⟨x, hx⟩, _⟩ := supAbs_spec hc
  obtain ⟨hu, hU⟩ := supLocal_spec N hc
  have hr := reproduce true hs hf
  have hi := integral_depth (ι := Fin (h+1)) true N s
  rw [Fintype.card_fin] at hr hi
  rw [Nat.add_sub_cancel] at hi
  rw [← hx]
  exact coarse_split hh hN hs hb hE he hobs hc hU hu (congrFun hr) hi x

/-- Lemma 11. The set F is E ∖ S, so the two parts are disjoint. -/
theorem removal_sup (hN : 1 ≤ N) (hl : 0 < l) (hE : MeasurableSet E)
    (he : (μ h).real E ≤ b) :
    ∃ S : Set (Domain h), MeasurableSet S ∧ S ⊆ E ∧
      (∀ j ∈ region h N, ∀ z, scale j * (∫ y in S, bump j z y ^ 4 ∂μ h) ≤ l) ∧
      ∀ v : Domain h → ℂ, Continuous v →
        (∫ x in E \ S, ‖v x‖^2 ∂μ h) ≤
          (2*b/l)*(2*Volume.load h N b/l)^(1/4:ℝ)*supLocal N v^2 := by
  obtain ⟨S, hS, hsub, hs, hd⟩ := select_region hN hl hE he
  refine ⟨S, hS, hsub, hs, fun v hv => ?_⟩
  have hb := measureReal_nonneg.trans he
  have ha := zero_lt_one.trans_le (load_ge h N hb)
  have ht := hd _ hv _ (supLocal_spec N hv).1
  exact (Real.sqrt_le_sqrt_iff (by positivity)).mp ht

/-- Lemma 12, including both operators and the exact local supremum. -/
theorem sparse_sup (w : Bool) (hN : 1 ≤ N) (hl : 0 < l)
    (hf : Continuous f) (hS : MeasurableSet S) (he : (μ h).real S ≤ b)
    (hd : ∀ j ∈ region h N, ∀ z, scale j * (∫ y in S, bump j z y ^ 4 ∂μ h) ≤ l) :
    let p : ℕ := 64*(h+1)
    supLocal N (fine h N w (S.indicator f)) ≤
      sparseConstant (h+1) p * l^(1-1/(2*(p:ℝ))) *
        (Volume.load h N b)^(1/(2*(p:ℝ))) * supAbs f := by
  intro p
  have hb := measureReal_nonneg.trans he
  have ha := zero_lt_one.trans_le (load_ge h N hb)
  obtain ⟨_, hm, hM⟩ := supAbs_spec hf
  rw [fine, act_indicator _ _ _ _ hS]
  exact supLocal_le (fun _ hj z => local_sparse w (by omega) hl ha hM hf hm hS he
    (load_depth h hN hb) hd hj z)

end HyperbolicCross.Kernel
