import PivotRestriction
import PivotChoice

/-! II785 and II791. On the raw pivot event, the common assignment
retains the volume bound at every dyadic level. Full-rank pieces are
accounted for separately in the bounded-length contribution. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

theorem pivot_tail (T : Parameters 4) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (hrank : a ≤ T.rank) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → (P^a)⁻¹ ≤ PaperI.ChartSelection.pivotMin
        (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 3) →
      ∀ e : ℕ, coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(36:ℝ))) := by
  obtain ⟨s,hs⟩ := allocated_tail T hU r m a b v hr τ β
  refine ⟨s,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres hp e
  rw [rqPart_restrict_d A q ℓ g S sub j e]
  · exact hs q ℓ g S _ j hP hQ hres (fun _ _ h => h.2) e
  intro Y hY hsub t hx
  refine pivot_mode hP hrank hres (input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ?_ t hx
  simpa only [input,current,state,LinearEquiv.symm_apply_apply] using hp Y hY hsub

#print axioms pivot_tail
end PaperII.DChart
