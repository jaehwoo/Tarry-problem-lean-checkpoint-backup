import IncMoment

/-! A measurable pointwise majorant before integrating. This permits
a union of two branches even without a measurable classification rule. -/
noncomputable section
open PaperI PaperI.Incidence MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Anchors

def Dominated {κ : Type} [Fintype κ] {k : ℕ} (vol : κ → ℝ)
    (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k)) (p T : ℝ) : Prop :=
  ∀ b : κ → ℝ, (∀ j, 0 ≤ b j) →
    ∃ f : CoefficientSpace k → ℝ≥0∞, Measurable f ∧
      (∀ F ∈ U, (ENNReal.ofReal (∑ j, if sel F j then b j * vol j else 0))^p ≤ f F) ∧
      (∫⁻ F, f F ∂coefficientMeasure k) ≤
        ENNReal.ofReal (T * ∑ j, b j ^ p * vol j ^ (p - (chi k : ℝ)))

theorem Dominated.estimate {κ : Type} [Fintype κ] {k : ℕ} {vol : κ → ℝ}
    {sel : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)} {p T : ℝ}
    (h : Dominated vol sel U p T) : Estimate vol sel U p T := by
  intro b hb
  obtain ⟨f,hf,hp,hi⟩ := h b hb
  exact (setLIntegral_mono hf hp).trans ((setLIntegral_le_lintegral U f).trans hi)

#print axioms Dominated.estimate
end PaperII.Anchors
