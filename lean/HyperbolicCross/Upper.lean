import HyperbolicCross.Design
import HyperbolicCross.Slices
import HyperbolicCross.UpperParameters

/-!
# Recursive tensor sampling

Split off a single coordinate. Its difference rule at level j kills frequencies
up to the preceding level. The remaining coordinates therefore see a smaller
cross. At each step take a union of Cartesian sampling sets, allowing repeats.
-/

noncomputable section
namespace HyperbolicCross

open AddCircle Finset Filter

variable {b h P : ℕ}

/-- Budget left to the other axes after taking a difference at level j. -/
def residual (P j : ℕ) := P - (j-1)

def pointBudget (b P h : ℕ) : ℕ := 4 * (8*(P+1))^h * b^(P+h)

def lossBudget (P h : ℕ) : ℝ := 3 * (6*((P:ℝ)+1))^h

theorem point_step (hb : 2 ≤ b) (h : ℕ) {j : ℕ} (hj : j ≤ P) :
    8*b^j * pointBudget b (residual P j) h ≤
      4*8*(8*(P+1))^h * b^(P+(h+1)) := by
  have hp : residual P j ≤ P := Nat.sub_le _ _
  have he : j + (residual P j + h) ≤ P + (h+1) := by unfold residual; omega
  unfold pointBudget
  calc
    _ = 4*8*(8*(residual P j+1))^h * b^(j+(residual P j+h)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hp)) _))
      (Nat.pow_le_pow_right (by omega) he)

theorem loss_mono (h : ℕ) {j : ℕ} (hj : j ≤ P) : lossBudget j h ≤ lossBudget P h := by
  unfold lossBudget
  gcongr

theorem single_design (hb : 2 ≤ b) (P : ℕ) :
    Design (Option (Fin 0)) (b^P) (pointBudget b P 0) (lossBudget P 0) := by
  classical
  let y : Fin 0 → UnitAddCircle := 0
  refine ⟨(nodes (b^P)).image (fun t => assemble t y), ?_, ?_⟩
  · exact card_image_le.trans (by simpa [pointBudget] using nodes_card (b^P))
  intro f hf c hc hs z
  have h := rule_bound (pow_pos (by omega : 0 < b) P) (z none) (fun t => f (assemble t y))
    hc (fun w hw => hs _ (mem_image_of_mem _ hw))
  rw [rule_exact hb hf] at h
  have hz : assemble (z none) y = z := by
    funext i
    cases i with
    | none => rfl
    | some i => exact Fin.elim0 i
  simpa only [hz, lossBudget, pow_zero, mul_one] using h

/-- Adjoining a coordinate by telescoping the exact rules on that axis. -/
theorem design_step {ι : Type} [Fintype ι] (hb : 2 ≤ b) (P : ℕ)
    (ih : ∀ r, Design ι (b^r) (pointBudget b r h) (lossBudget r h)) :
    Design (Option ι) (b^P) (pointBudget b P (h+1)) (lossBudget P (h+1)) := by
  classical
  unfold Design at ih
  choose V hV hv using ih
  let S (j : ℕ) := (diffNodes b j ×ˢ V (residual P j)).image
      (fun p => assemble p.1 p.2)
  let W := (range (P+1)).biUnion S
  refine ⟨W, ?_, ?_⟩
  · have step (j) (hj : j ∈ range (P+1)) :
        (S j).card ≤ 4*8*(8*(P+1))^h * b^(P+(h+1)) := by
      refine card_image_le.trans ?_
      rw [card_product]
      exact (Nat.mul_le_mul (diffNodes_card hb _) (hV _)).trans
        (point_step hb h (Nat.le_of_lt_succ (mem_range.mp hj)))
    exact card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ _ step).trans_eq (by
        rw [card_range, smul_eq_mul, pointBudget, pow_succ (8 * (P+1))]
        ring))
  intro f hf c hc hs z
  let x := z none
  let y (i : ι) := z (some i)
  let g (t) := f (assemble t y)
  let F (j : ℕ) (u : ι → UnitAddCircle) := diffRule b j x (fun t => f (assemble t u))
  have bound (j) (hj : j ∈ range (P+1)) :
      ‖diffRule b j x g‖ ≤ lossBudget P h * (6*c) := by
    have hjp := Nat.le_of_lt_succ (mem_range.mp hj)
    have hmem : F j ∈ crossSpace ι (b^(residual P j)) := slice_mem hb hjp hf x
    have hgrid : ∀ u ∈ V (residual P j), ‖F j u‖ ≤ 6*c := by
      intro u hu
      refine diffRule_bound hb j x (fun t => f (assemble t u)) hc ?_
      intro t ht
      apply hs (assemble t u)
      refine mem_biUnion.mpr ⟨j, hj, ?_⟩
      exact mem_image.mpr ⟨(t,u), mem_product.mpr ⟨ht, hu⟩, rfl⟩
    exact (hv _ _ hmem (6*c) (by positivity) hgrid y).trans
      (mul_le_mul_of_nonneg_right (loss_mono h (Nat.sub_le _ _)) (by positivity))
  have hz : assemble x y = z := by
    funext i
    cases i <;> rfl
  calc
    ‖f z‖ = ‖∑ j ∈ range (P+1), diffRule b j x g‖ := by
      rw [diffRule_sum]
      unfold g
      rw [rule_exact hb hf, hz]
    _ ≤ ∑ j ∈ range (P+1), ‖diffRule b j x g‖ := norm_sum_le _ _
    _ ≤ _ := (sum_le_card_nsmul _ _ _ bound).trans_eq (by
      rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, lossBudget, lossBudget,
        pow_succ]
      ring)

/-- Concrete finite grid theorem before the choice of radix and number of levels. -/
theorem tensor_design (hb : 2 ≤ b) (h : ℕ) (ι : Type) [Fintype ι]
    (hd : Fintype.card ι = h+1) (P : ℕ) :
    Design ι (b^P) (pointBudget b P h) (lossBudget P h) := by
  induction h generalizing ι P with
  | zero =>
    exact (single_design hb P).reindex (Fintype.equivOfCardEq (by simp [hd]))
  | succ h ih =>
    have prev := ih (Fin (h+1)) (Fintype.card_fin _)
    exact (design_step hb P prev).reindex (Fintype.equivOfCardEq (by simp [hd]))

/-- Stable norming at polynomial oversampling with a constant uniform in η. -/
theorem sampling_power_upper {η : ℝ} (hh : 1 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1)
    (ι : Type) [Fintype ι] (hd : Fintype.card ι = h+1) :
    ∀ᶠ N : ℕ in atTop, ∃ W : Finset (ι → UnitAddCircle),
      (W.card : ℝ) ≤ (N:ℝ)^(1+η) ∧
        Norms N W (3*(12*((h:ℝ)+1))^h*(η⁻¹)^h) := by
  filter_upwards [upper_parameters hh hη hη1] with N hN
  obtain ⟨b, P, hb, hp, hn, hB⟩ := hN
  obtain ⟨W, hcard, hW⟩ := tensor_design hb h ι hd P
  exact ⟨W, (Nat.cast_le.mpr hcard).trans hn, (hW.restrict hp hB).real⟩

end HyperbolicCross
