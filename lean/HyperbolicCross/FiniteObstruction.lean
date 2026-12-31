import HyperbolicCross.Lower

/-!
# Finite obstructions from overlapping peaks

The same row budget yields a weighted sample obstruction and an unweighted
exceptional-set obstruction. The frequency assumption concerns only the
individual squares. Translation and linear combination preserve membership.
-/

noncomputable section
namespace HyperbolicCross

open Finset MeasureTheory

variable {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq I]
  {p : I → (ι → UnitAddCircle) → ℝ} {N m : ℕ} {α b B : ℝ}
  {W : Finset (ι → UnitAddCircle)}

/-- Continuous peaks with a common centre, bounded row integrals and
individual squares in the frequency cross. -/
structure PeakFamily (N : ℕ) (α : ℝ) (p : I → (ι → UnitAddCircle) → ℝ) : Prop where
  continuous : ∀ i, Continuous (p i)
  nonneg : ∀ i x, 0 ≤ p i x
  le_one : ∀ i x, p i x ≤ 1
  centre : ∀ i, p i 0 = 1
  row_bound : ∀ i, (∫ x, row p i x ∂torusMeasure ι) ≤ α
  square_mem : ∀ i, (fun x => ((p i x ^ 2 : ℝ) : ℂ)) ∈ crossSpace ι N

/-- A single translate of the weighted sum of all the squares. -/
def peakSum (p : I → (ι → UnitAddCircle) → ℝ) (z : ι → UnitAddCircle)
    (c : I → ℝ) (x : ι → UnitAddCircle) : ℝ :=
  ∑ i, c i * p i (x+z)^2

theorem PeakFamily.overlaps (H : PeakFamily N α p) (i : I) :
    (∑ j ∈ univ.erase i, ∫ x, p i x * p j x ∂torusMeasure ι) ≤ α := by
  have hr := H.row_bound i
  unfold row at hr
  rwa [integral_finsetSum _ (f := fun j x => p i x * p j x)
    (fun j _ => integrable_compact_real ((H.continuous i).mul (H.continuous j)))] at hr

theorem PeakFamily.peakSum_mem (H : PeakFamily N α p) (z : ι → UnitAddCircle) (c : I → ℝ) :
    (fun x => (peakSum p z c x : ℂ)) ∈ crossSpace ι N := by
  have hm := Submodule.sum_mem (crossSpace ι N) (t := univ)
    (fun i _ => Submodule.smul_mem _ (c i : ℂ) (translate_mem z (H.square_mem i)))
  convert hm using 1
  funext x
  simp [peakSum, Finset.sum_apply, Pi.smul_apply]

variable [Nonempty I]

theorem PeakFamily.alpha_nonneg (H : PeakFamily N α p) : 0 ≤ α :=
  let i := Classical.arbitrary I
  (integral_nonneg (row_nonneg H.nonneg i)).trans (H.row_bound i)

/-- The sample obstruction is attained by strictly positive weights at one
common translation for every choice of the finite sample set. -/
theorem PeakFamily.sampling_witness (H : PeakFamily N α p) (hw : W.card ≤ m) :
    ∃ (z : ι → UnitAddCircle) (c : I → ℝ), (∀ i, 0 < c i) ∧
      (fun x => (peakSum p z c x : ℂ)) ∈ crossSpace ι N ∧
      (∀ w ∈ W, |peakSum p z c w| ≤ 1) ∧
      (Fintype.card I : ℝ) / (1 + (m:ℝ)*α) ≤ peakSum p z c (-z) := by
  have ha := H.alpha_nonneg
  obtain ⟨z, c, hc, hW, hpeak⟩ :=
    weighted_peak H.continuous H.nonneg H.le_one ha H.overlaps W
  refine ⟨z, c, hc, H.peakSum_mem z c, ?_, ?_⟩
  · intro w hw'
    have hpos : 0 ≤ peakSum p z c w :=
      sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
    rw [abs_of_nonneg hpos]
    exact hW w hw'
  · rw [div_le_iff₀ (by positivity)]
    simp only [peakSum, neg_add_cancel, H.centre, one_pow, mul_one]
    exact hpeak.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) ha) _)
      (sum_nonneg fun i _ => (hc i).le))


/-- The superlevel set of the unweighted sum is small and the sum peaks
at the common centre. All values outside this set are bounded by two. -/
theorem PeakFamily.missing_witness (H : PeakFamily N α p) :
    let f := fun x => ∑ i, p i x^2
    let E := {x | 2 < f x}
    (fun x => (f x : ℂ)) ∈ crossSpace ι N ∧ MeasurableSet E ∧
      (torusMeasure ι).real E ≤ (Fintype.card I : ℝ) * α ∧
      (∀ x ∉ E, |f x| ≤ 2) ∧ f 0 = (Fintype.card I : ℝ) := by
  intro f E
  have hc := H.continuous
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨?_, (isOpen_lt continuous_const hf).measurableSet,
    visible_volume hc H.nonneg H.le_one H.overlaps, ?_, ?_⟩
  · simpa only [peakSum, f, one_mul, add_zero] using H.peakSum_mem 0 (fun _ => 1)
  · intro x hx
    have hpos : 0 ≤ f x := sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg hpos]
    exact le_of_not_gt hx
  · simp [f, H.centre]

theorem Norms.finite_obstruction (hW : Norms N W B) (hw : W.card ≤ m)
    (H : PeakFamily N α p) : (Fintype.card I : ℝ) / (1 + (m:ℝ)*α) ≤ B := by
  obtain ⟨z, c, _, hmem, hsmall, hlarge⟩ := H.sampling_witness hw
  have h := hW (peakSum p z c) hmem 1 zero_le_one hsmall (-z)
  rw [mul_one] at h
  exact hlarge.trans ((le_abs_self _).trans h)

theorem Controls.finite_obstruction (hC : Controls ι N b B) (H : PeakFamily N α p)
    (hbudget : (Fintype.card I : ℝ) * α ≤ b) : (Fintype.card I : ℝ) / 2 ≤ B := by
  obtain ⟨hmem, he, hvol, hsmall, hlarge⟩ := H.missing_witness
  have h := hC _ hmem _ he (hvol.trans hbudget) 2 (by norm_num)
    (Filter.Eventually.of_forall hsmall) 0
  dsimp only at hlarge
  rw [hlarge] at h
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((le_abs_self _).trans h)

/-- The finite obstruction. Each conclusion is uniform over all valid
sampling or exceptional-set constants. -/
theorem finite_obstruction (H : PeakFamily N α p) :
    (∀ (W : Finset (ι → UnitAddCircle)) (m : ℕ) (B : ℝ), Norms N W B → W.card ≤ m →
      (Fintype.card I : ℝ) / (1 + (m:ℝ)*α) ≤ B) ∧
    (∀ b B : ℝ, Controls ι N b B → (Fintype.card I : ℝ) * α ≤ b →
      (Fintype.card I : ℝ) / 2 ≤ B) :=
  ⟨fun _ _ _ hW hw => hW.finite_obstruction hw H,
    fun _ _ hC hbudget => hC.finite_obstruction H hbudget⟩


variable {h K L t : ℕ}

/-- The separated grid has exactly the stated cardinality and satisfies all
the peak hypotheses, including the row bound in integral form. -/
theorem separated_shapes (ht : 1 ≤ t) (hL : 2*t*h*K ≤ L) (hN : 2^(L+(h+1)) ≤ N) :
    Fintype.card (Grid h K) = (K+1)^h ∧
    PeakFamily N (((2:ℝ)^L)⁻¹ * 5^h * ((2:ℝ)^t)⁻¹)
      (fun u : Grid h K => atom (shape L t u)) := by
  refine ⟨grid_card h K, fun _ => atom_continuous _, fun _ => atom_nonneg _,
    fun _ => atom_le_one _, fun _ => atom_zero _, ?_, ?_⟩
  · intro i
    unfold row
    rw [integral_finsetSum _ (f := fun j x => atom (shape L t i) x * atom (shape L t j) x)
      (fun j _ => integrable_compact_real ((atom_continuous _).mul (atom_continuous _))),
      mul_assoc]
    exact overlap_row hL ht i
  · intro i
    have hfreq : 2 ^ (∑ l, shape L t i l) * 2 ^ Fintype.card (Axes h) ≤ N := by
      simpa only [shape_sum hL i, Axes, Fintype.card_option, Fintype.card_fin, pow_add] using hN
    simpa only [add_zero] using atom_shift_sq_mem (shape L t i) 0 hfreq

/-- Both denominator bounds with the explicit separated-shape parameters. -/
theorem separated_obstruction (ht : 1 ≤ t) (hL : 2*t*h*K ≤ L) (hN : 2^(L+(h+1)) ≤ N) :
    let a := ((2:ℝ)^L)⁻¹ * 5^h * ((2:ℝ)^t)⁻¹
    (∀ (W : Finset (Axes h → UnitAddCircle)) (m : ℕ) (B : ℝ), Norms N W B → W.card ≤ m →
      ((K:ℝ)+1)^h / (1 + (m:ℝ)*a) ≤ B) ∧
    (∀ b B : ℝ, Controls (Axes h) N b B → ((K:ℝ)+1)^h * a ≤ b →
      ((K:ℝ)+1)^h / 2 ≤ B) := by
  obtain ⟨hcard, H⟩ := separated_shapes ht hL hN
  simpa only [hcard, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Axes] using finite_obstruction H

end HyperbolicCross
