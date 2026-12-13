import PaperILean.CommonNullBandTemplate

namespace PaperI.CorridorBands
open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
noncomputable section

/-- Joint Borel partition of the original bounded core, with no global
boundedness premise on off-domain sections of the coefficient family. -/
theorem scale_box_certificate_band_partition (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedPiecewiseNashExtensions) {α : Type} [Fintype α]
    (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (hA : HasPolynomialSignDescription A)
    (d : (α → ℝ) → Plane → ℝ) (hD : HasPolynomialSignDescription (fieldGraph d))
    (C₀ k : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P τ c CP T : ℝ),
      1 ≤ P → 1 ≤ τ → 0 < c → c ≤ 1/4 → 2 ≤ CP → 2 ≤ T → c⁻¹+CP ≤ P^k →
      ∃ B : CertificateBandTemplate (α ⊕ Unit), (B.count : ℝ) ≤ K * (P*(1+Real.log T))^2 ∧
        ∀ (p : α → ℝ) (U : ℝ) (E : Set Plane), 0 ≤ U →
          (∀ q ∈ planeFiber A p, |q.1| ≤ T ∧ |q.2| ≤ T) →
          closure (planeFiber A p) ⊆ E → ContinuousOn (d p) E →
          (∀ q ∈ closure (planeFiber A p), |d p q| ≤ T) →
          (∀ q ∈ planeFiber A p, ∃ u : ℝ, HasDerivAt (fun t => d p (t,q.2)) u q.1 ∧ |u| ≤ U) →
          CertificateBandCertification B (Sum.elim p (fun _ => T))
            (planeFiber A p) E (d p) (widthCutoff P τ C₀) c CP τ T U := by
  obtain ⟨K,hK,h⟩ := published_uniform_certificate_band_partition hCell hHardt hQE hNash (scaleBoxFamily A)
    (hQE.finite_sign_description _ (scaleBoxFamily_definable (hasPolynomialSignDescription_definable hA)))
    (enlargeField d) (enlargeFieldGraph_definable (hasPolynomialSignDescription_definable hD))
    (scaleBoxFamily_bounded A) C₀ k hC₀
  refine ⟨K,hK,?_⟩
  intro P τ c CP T hP hτ hc hc' hCP hT hk
  obtain ⟨B,hB,hP⟩ := h P τ c CP T hP hτ hc hc' hCP hT hk
  refine ⟨B,hB,?_⟩
  intro p U E hU hxy hClosure hCont hD0 hDeriv
  have he := scaleBoxFamily_realize A p T hxy
  have hfield : enlargeField d (Sum.elim p (fun _ : Unit => T)) = d p := rfl
  have hp := hP (Sum.elim p (fun _ : Unit => T)) U E hU
  rw [he,hfield] at hp
  exact hp hxy hClosure hCont hD0 hDeriv

end

end PaperI.CorridorBands
