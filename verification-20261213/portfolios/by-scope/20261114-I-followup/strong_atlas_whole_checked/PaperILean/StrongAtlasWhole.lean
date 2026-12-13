import PaperILean.StrongAtlasSelectedJacobians
import PaperILean.StrongAtlasFiberCount

noncomputable section

namespace PaperI.StrongAtlas

open Filter
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)

def StrongAtlasRegularOn (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (U : Set (NonconstantCoefficients D)) : Prop :=
  ∀ a ∈ U, ContDiffAt ℝ (2*D : ℕ) Γ (a,0) ∧
    (∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), normalAtParameter D p 1 (Γ p)=0) ∧
    normalAtParameter D (a,0) 2 (Γ (a,0)) ≠ 0 ∧
    DifferentiableAt ℝ (retainedActualOutput D w ψ Γ) a ∧
    actualRetainedJacobian D hD w ψ Γ a ≠ 0

/-- Paper I, coefficient coordinates including Fxx. The local branch is
constructed from the original normalized germ and its simple pivot. The
uniform bound is over all selected regular branches and fixed seed values. -/
theorem strong_atlas_whole (D : ℕ) (hD : 6≤D)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) :
    (∀ w, Fintype.card (RetainedRows w D) = PaperI.dimension D) ∧
    (∃ (g : Polynomial ℝ) (K : ℝ), g.eval 0 ≠ 0 ∧ g.natDegree ≤ tD D/2 ∧ 0<K ∧
      ∀ (a : NonconstantCoefficients D) (c : Tangent → ℝ)
        (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent),
        c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
        (∀ᶠ t in 𝓝 (0 : Tangent), normalAtParameter D (a,t) 1 (c t)=0) →
        normalAtParameter D (a,0) 2 0 ≠ 0 →
        ψ 0=0 → HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0 →
        ContDiffAt ℝ (2*D : ℕ) ψ 0 →
        ∃ (Γ : CoefficientParameters D → ℝ) (Ω : Set (CoefficientParameters D)),
          IsOpen Ω ∧ (a,0)∈Ω ∧ ContDiffOn ℝ (2*D+3 : ℕ) Γ Ω ∧
          (∀ p ∈ Ω, normalAtParameter D p 1 (Γ p)=0 ∧ normalAtParameter D p 2 (Γ p)≠0) ∧
          ((fun v => Γ (a,v)) =ᶠ[𝓝 (0 : Tangent)] c) ∧
          (∀ w, retainedActualOutput D w ψ Γ a =
            fun r => actualOutputWithGraph D w ψ c (zeroInsert (zeroIndex D) a) r.val) ∧
          (∀ w, ContDiffAt ℝ 1 (retainedActualOutput D w ψ Γ) a) ∧
          let A := spatialTaylorCoeff 2 0 (c ∘ ψ)
          let b := spatialTaylorCoeff 1 1 (c ∘ ψ)
          let C := spatialTaylorCoeff 0 2 (c ∘ ψ)
          let p := normalAtParameter D (a,0) 2 0
          let J := |(tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det|^(chi D) *
            |p|⁻¹^((D-2)^2+2)
          |actualRetainedJacobian D hD false ψ Γ a| = J *
              |∑ j ∈ Finset.range (tD D/2+1), g.coeff j * (A*C)^j * b^(tD D-2*j)| ∧
          (b≠0 → |actualRetainedJacobian D hD false ψ Γ a| =
            J * |b^(tD D)*g.eval (A*C/b^2)|) ∧
          |actualRetainedJacobian D hD true ψ Γ a| = K * J * |A|^(tD D)) ∧
    (∃ N : ℕ, ∀ (w : Bool) (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
      (U : Set (NonconstantCoefficients D)) (y : RetainedRows w D → ℝ),
      ContDiffAt ℝ (2*D : ℕ) ψ 0 → ψ 0=0 →
      StrongAtlasRegularOn D hD w ψ Γ U →
      Finite {a : NonconstantCoefficients D | a∈U ∧ retainedActualOutput D w ψ Γ a=y} ∧
      Nat.card {a : NonconstantCoefficients D | a∈U ∧ retainedActualOutput D w ψ Γ a=y}≤N) := by
  obtain ⟨hc,hJ⟩ := strong_atlas_selected_jacobians D hD
  refine ⟨hc,hJ,?_⟩
  obtain ⟨N0,h0⟩ := strong_atlas_uniform_regular_fibers D hD false hCells hHardt hQQE
  obtain ⟨N1,h1⟩ := strong_atlas_uniform_regular_fibers D hD true hCells hHardt hQQE
  refine ⟨max N0 N1,?_⟩
  intro w
  cases w with
  | false =>
    intro ψ Γ U y hψ hψ0 hR
    obtain ⟨hf,hc⟩ := h0 ψ Γ U y hψ hψ0 hR
    exact ⟨hf,hc.trans (le_max_left _ _)⟩
  | true =>
    intro ψ Γ U y hψ hψ0 hR
    obtain ⟨hf,hc⟩ := h1 ψ Γ U y hψ hψ0 hR
    exact ⟨hf,hc.trans (le_max_right _ _)⟩

end PaperI.StrongAtlas
