import PaperILean.FixedNetCoefficientStage

/-! The fixed-label event of I1355--1360 and the finite class sum of I2100.
The determinants and comparisons concern the sample states of the assigned
piece. The nets are common to all coefficient phases in a class. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PaperI.AssignedNetVolume
open OriginalSamplingComparisons FixedNetCoefficientStage

/-- The output of the assignment contains its length tag, which can vary with
the phase even if an interval has the same local index. -/
def scaleEvent {k : ℕ} {Label Piece : Type*}
    (assign : CoefficientSpace k → Label → Option (Piece × ℝ)) (j : Label) (H : ℝ) :
    Set (CoefficientSpace k) := {J | ∃ p, assign J j = some (p,H)}

theorem measurable_scaleEvent {k : ℕ} {Label Piece : Type*} [Countable Piece]
    (assign : CoefficientSpace k → Label → Option (Piece × ℝ)) (j : Label) (H : ℝ)
    (fibers : ∀ p, MeasurableSet {J | assign J j = some (p,H)}) :
    MeasurableSet (scaleEvent assign j H) := by
  have eqset : scaleEvent assign j H = ⋃ p, {J | assign J j = some (p,H)} := by
    ext J
    simp [scaleEvent]
  rw [eqset]
  exact MeasurableSet.iUnion fibers

/-- The exponent precedes the nets, the assignment and the phase. The event
uses the same assignment and original label in every class. Each comparison
uses the actual tuple for that label and piece. -/
theorem assigned_class_volume (k r : ℕ) (Ct Cm Cw : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {Label Piece Class : Type} [Fintype Class]
      (P H : ℝ) (assign : CoefficientSpace k → Label → Option (Piece × ℝ)) (j : Label)
      (actual : CoefficientSpace k → Label → Piece → Fin (r+1) → Fin 6 → ℝ)
      (nets : Class → Fin r → Finset (Fin 6 → ℝ)) (Δ : Class → ℝ) (N : Class → ℕ),
      2 ≤ P → (∀ c, 0 < Δ c) → (∀ c i, (nets c i).card ≤ N c) →
      (∀ J p, assign J j = some (p,H) → ∃ c, ∃ z : NetChoice (nets c),
        ∃ w : Certificate k (r+1),
          w.actual = actual J j p ∧ SquaredEligible k r (nets c) (P^Ct) (Δ c) P Cm z w ∧
          coordinateL2Norm (completeSampleMap k (r+1) (actual J j p) J) ≤ P^Cw) →
      coefficientMeasure k (scaleEvent assign j H) ≤
        ∑ c, ENNReal.ofReal (P^E*(Δ c)⁻¹) * (N c : ℝ≥0∞)^r := by
  obtain ⟨E, hE, fixed⟩ := squaredEnvelope_polynomial_bound k r Ct Cm Cw
  refine ⟨E, hE, ?_⟩
  intro Label Piece Class _ P H assign j actual nets Δ N hP hΔ hN cover
  let env := fun c => squaredEnvelope k r (nets c) (P^Ct) (Δ c) P Cm (P^Cw)
  have subset : scaleEvent assign j H ⊆ ⋃ c, env c := by
    rintro J ⟨p, assigned⟩
    obtain ⟨c, z, w, hw, eligible, window⟩ := cover J p assigned
    exact mem_iUnion.mpr ⟨c, z, w, eligible, by simpa only [hw] using window⟩
  calc
    _ ≤ coefficientMeasure k (⋃ c, env c) := measure_mono subset
    _ ≤ ∑ c, coefficientMeasure k (env c) := measure_iUnion_fintype_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun c _ => fixed P (Δ c) (N c) (nets c) hP (hΔ c) (hN c))

end PaperI.AssignedNetVolume
