import PaperILean.StrongAtlasRootRecurrence
import PaperILean.StrongAtlasMovingDeterminant

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (fullPolynomial)

/-- The literal first-normal equations determine the retained graph jet at
each fixed simple normal root. Both equations use the same external seed jet. -/
theorem normal_restriction_graph_jet_unique (D N : ℕ) (F : FullCoefficients D)
    (c c' ψ₀ ψ₁ : BiPoly) (a : ℝ)
    (hc : constantCoeff c = a) (hc' : constantCoeff c' = a)
    (hψ₀ : constantCoeff ψ₀ = 0) (hψ₁ : constantCoeff ψ₁ = 0)
    (hp : normalValue D F 2 ![a, 0, 0] ≠ 0)
    (heq : ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N →
      coeff e (substitutedRestriction D ![c, ψ₀, ψ₁] 1 F) = 0)
    (heq' : ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N →
      coeff e (substitutedRestriction D ![c', ψ₀, ψ₁] 1 F) = 0) :
    ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N → coeff e c = coeff e c' := by
  exact regular_graph_root_jet_unique N
    (NormalFiltrationAction.normalDerivative 1 (fullPolynomial D F).val)
    c c' ψ₀ ψ₁ a hc hc' hψ₀ hψ₁ hp heq heq'

end PaperI.StrongAtlas
