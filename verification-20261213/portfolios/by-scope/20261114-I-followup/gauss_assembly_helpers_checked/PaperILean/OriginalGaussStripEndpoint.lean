import PaperILean.OriginalGaussFixedFrameArea
import PaperILean.OriginalRoundedComponentStrip
import PaperILean.OriginalCommonStripCatalogue

/-! Fixed-original-frame endpoint and prepared strip transfer for an assigned
component of a single lifted chart. The valid cut/interior catalogue and the
original relative packing are separate input obligations. -/
noncomputable section
namespace PaperI
open Metric MeasureTheory Set

theorem originalGauss_centerline_arbitrary_reference
    {Ω : Type*} [MeasurableSpace Ω] {B : OriginalBorelStripFamily Ω} {N : ℕ}
    {Q L : ℝ} {ω : Ω} (h : B.PhysicalPreparedAt N Q L ω)
    (s s₀ : ℝ) (hs : s ∈ Icc (B.left ω) (B.right ω)) (hs₀ : s₀ ∈ Icc (B.left ω) (B.right ω)) :
    |B.graph (ω,s) - B.graph (ω,s₀)| ≤ 2 * Q * L := by
  have hp := h.2.2.1 s hs 0 (Nat.zero_le N)
  have hp₀ := h.2.2.1 s₀ hs₀ 0 (Nat.zero_le N)
  simp only [iteratedDeriv_zero, pow_zero, div_one] at hp hp₀
  calc
    |B.graph (ω,s) - B.graph (ω,s₀)| =
        |(B.graph (ω,s) - B.graph (ω,B.reference ω)) -
          (B.graph (ω,s₀) - B.graph (ω,B.reference ω))| := by congr 1; ring
    _ ≤ |B.graph (ω,s) - B.graph (ω,B.reference ω)| +
          |B.graph (ω,s₀) - B.graph (ω,B.reference ω)| := abs_sub _ _
    _ ≤ _ := by linarith

theorem originalGauss_rounded_component_fixed_candidate
    {ρ : Type} {ι : Type*} {G : Set ((ρ ⊕ Fin 2) → ℝ)}
    {D : JointComponentPartition (planarBoundedBandFamily G)} {i : Fin D.count}
    {B : OriginalBorelStripFamily (originalJointPositiveWidthDomain ρ)}
    {N : ℕ} {Q R : ℝ} {p : originalJointPositiveWidthDomain ρ}
    (h : B.RoundedComponentAt D i N Q p) (hR : 0 ≤ R)
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hradius : 0 ≤ p.val (Sum.inl (Sum.inr ()))) (hE : IsOpen E) (hbound : Bornology.IsBounded E)
    (hproj : (WithLp.equiv 2 (Fin 2 → ℝ)) '' E =
      projectionFiber G (fun r => p.val (Sum.inl (Sum.inl r))))
    (hbox : (WithLp.equiv 2 (Fin 2 → ℝ)) '' E ⊆ planarCoordinateBox (p.val (Sum.inl (Sum.inr ()))))
    (fixed normalized : ι → Fin 6 → ℝ) (candidates : ι → Set (Fin 6 → ℝ))
    (hL : 0 ≤ roundedDyadicScale (originalJointComponentScale D i p.val))
    (hComparison : ∀ j, dist (originalGaussProjection (normalized j)) (originalGaussProjection (fixed j)) ≤ R)
    (hHere : ∀ j, originalGaussProjection (normalized j) ∈ bufferedBandComponent E (p.val (Sum.inr ()))
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (B.anchor p)))
    (hCandidates : ∀ j g, g ∈ candidates j →
      originalGaussProjection g ∈ bufferedBandComponent E (p.val (Sum.inr ()))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (B.anchor p)) ∪ B.strip p (p.val (Sum.inr ()))) :
    let L := roundedDyadicScale (originalJointComponentScale D i p.val)
    let W := roundedDyadicScale (p.val (Sum.inr ()))
    let S := B.strip p (p.val (Sum.inr ()))
    1 ≤ W ∧ W ≤ L ∧ B.PhysicalPreparedAt N Q L p ∧
      S ⊆ E ∧ MeasurableSet S ∧ L*W/Q ≤ volume.real S ∧
      volume (originalGaussCandidateProjection fixed candidates) ≤ ENNReal.ofReal (Real.pi * (R+2)^2 * L^2) ∧
      volume (originalGaussCandidateProjection fixed candidates) ≠ ⊤ ∧
      volume.real (originalGaussCandidateProjection fixed candidates) ≤ Real.pi * (R+2)^2 * L^2 := by
  obtain ⟨_,hW,hWL,hprep,_,_,_,_,hvol⟩ := h
  obtain ⟨hsub,hs,_,hlower,hEndpoint⟩ := hvol E hradius hE hbound hproj hbox
  refine ⟨hW,hWL,hprep,hsub,hs,hlower,?_⟩
  apply originalGaussCandidateProjection_area fixed normalized candidates hR hL
  · intro j
    exact (hComparison j).trans (le_mul_of_one_le_right hR (hW.trans hWL))
  · intro j g hg
    exact mem_closedBall.mp ((hEndpoint (originalGaussProjection (normalized j)) (hHere j)).1
      (hCandidates j g hg))

end PaperI
