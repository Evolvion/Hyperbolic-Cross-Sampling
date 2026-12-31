import HyperbolicCross.Design

/-!
# Deterministic adaptive recovery with adversarial errors

Every internal node specifies one location and a continuation for every
possible complex response. A leaf returns an arbitrary bounded function.
The same location may be queried repeatedly, each time with a fresh error.
-/

noncomputable section

namespace HyperbolicCross.Recovery

/-- No regularity is imposed on the answer beyond boundedness. -/
abbrev Output (X : Type) := {g : X → ℂ // ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M}

/-- The index bounds the number of queries on each branch. -/
inductive Strategy (X : Type) : ℕ → Type where
  | stop {n : ℕ} (out : Output X) : Strategy X n
  | query {n : ℕ} (x : X) (next : ℂ → Strategy X n) : Strategy X (n+1)

variable {X : Type} {n : ℕ}

/-- An output is possible when every response is within ε of the input value. -/
def Reachable (f : X → ℂ) (ε : ℝ) : {n : ℕ} → Strategy X n → Output X → Prop
  | _, .stop a, out => out = a
  | _, .query x next, out => ∃ z : ℂ, ‖z - f x‖ ≤ ε ∧ Reachable f ε (next z) out

/-- An adversary can answer zero throughout for every input small on a
single set, even when queries are chosen adaptively. -/
theorem zero_branch (A : Strategy X n) (ε : ℝ) :
    ∃ W : Finset X, W.card ≤ n ∧ ∃ out : Output X, ∀ f : X → ℂ,
      (∀ w ∈ W, ‖f w‖ ≤ ε) → Reachable f ε A out := by
  classical
  induction A with
  | stop out => exact ⟨∅, by simp, out, fun _ _ => by rw [Reachable]⟩
  | query x next ih =>
    obtain ⟨W, hw, out, ho⟩ := ih 0
    refine ⟨insert x W, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hw), out, ?_⟩
    intro f hf
    rw [Reachable]
    exact ⟨0, by simpa using hf x (Finset.mem_insert_self _ _),
      ho f (fun w h => hf w (Finset.mem_insert_of_mem h))⟩

/-- Fixed-location sampling followed by a decoder is a special case. -/
def fixed : (n : ℕ) → (Fin n → X) → ((Fin n → ℂ) → Output X) → Strategy X n
  | 0, _, R => .stop (R (fun j => Fin.elim0 j))
  | n+1, loc, R => .query (loc 0) fun z =>
      fixed n (fun i => loc i.succ) (fun d => R (Fin.cons z d))

theorem fixed_output {f : X → ℂ} {ε : ℝ} {out : Output X}
    {loc : Fin n → X} {R : (Fin n → ℂ) → Output X}
    (h : Reachable f ε (fixed n loc R) out) :
    ∃ d : Fin n → ℂ, out = R d ∧ ∀ i, ‖d i - f (loc i)‖ ≤ ε := by
  induction n with
  | zero =>
    rw [fixed, Reachable] at h
    exact ⟨_, h, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [fixed, Reachable] at h
    obtain ⟨z, hz, hh⟩ := h
    obtain ⟨d, hd, he⟩ := ih hh
    refine ⟨Fin.cons z d, hd, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hz
    | succ i => simpa only [Fin.cons_succ] using he i

/-- A uniform worst-case error guarantee with no amplitude restriction. -/
def Achieves (ι : Type) [Fintype ι] (N m : ℕ) (ε E : ℝ) : Prop :=
  ∃ n : ℕ, n ≤ m ∧ ∃ A : Strategy (ι → UnitAddCircle) n, ∀ f ∈ crossSpace ι N,
    ∀ out, Reachable f ε A out → ∀ x, ‖out.val x - f x‖ ≤ E

variable {ι : Type} [Fintype ι] {N m : ℕ} {ε B : ℝ}

/-- The two indistinguishable inputs f and -f force a norming inequality
on the zero-response sample set. -/
theorem Achieves.design (ha : Achieves ι N m ε (ε * B)) (hε : 0 < ε) (hB : 0 ≤ B) :
    Design ι N m B := by
  obtain ⟨n, hn, A, ha⟩ := ha
  obtain ⟨W, hw, out, ho⟩ := zero_branch A ε
  have hsmall (f) (hf : f ∈ crossSpace ι N) (hs : ∀ w ∈ W, ‖f w‖ ≤ ε) (x) :
      ‖f x‖ ≤ ε * B := by
    have hp := ha _ hf _ (ho _ hs) x
    have hm := ha _ ((crossSpace ι N).neg_mem hf) _
      (ho _ (fun w hw => by simpa using hs w hw)) x
    rw [Pi.neg_apply] at hm
    have hh := (norm_sub_le _ _).trans (add_le_add hm hp)
    rw [show (out.val x - -f x) - (out.val x - f x) = (2 : ℂ) * f x by ring,
      norm_mul, Complex.norm_ofNat] at hh
    linarith
  refine ⟨W, hw.trans hn, ?_⟩
  intro f hf c hc hs x
  apply le_of_forall_pos_le_add
  intro δ hδ
  let a := c + δ / (B + 1)
  have hB' : 0 < B + 1 := by positivity
  have ha : c < a := lt_add_of_pos_right _ (div_pos hδ hB')
  have ha' := hc.trans_lt ha
  have ht := div_pos hε ha'
  have he (y) : ‖(((ε / a : ℝ) : ℂ) • f) y‖ = ε / a * ‖f y‖ := by
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hz : ε / a * ‖f x‖ ≤ ε * B := by
    rw [← he]
    apply hsmall _ ((crossSpace ι N).smul_mem _ hf)
    intro w h
    rw [he]
    exact (mul_le_mul_of_nonneg_left ((hs w h).trans ha.le) ht.le).trans_eq
      (div_mul_cancel₀ _ ha'.ne')
  rw [div_mul_eq_mul_div, div_le_iff₀ ha', mul_assoc] at hz
  refine (le_of_mul_le_mul_left hz hε).trans ?_
  unfold a
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (div_pos hδ hB').le).trans_eq
    (mul_div_cancel₀ δ hB'.ne'))

end HyperbolicCross.Recovery
