import PaperILean.StrongAtlasWholeJacobian

noncomputable section

namespace PaperI.StrongAtlas

open Filter MvPolynomial
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

private theorem abs_from_signed_pivot (d : ℕ) (p x v : ℝ) (hp : p≠0)
    (h : (-p)^d*x=v) : |x| = |p|⁻¹^d*|v| := by
  have he := congrArg abs h
  rw [abs_mul,abs_pow,abs_neg] at he
  have h' : (|p|^d)⁻¹ * (|p|^d*|x|) = (|p|^d)⁻¹*|v| := congrArg ((|p|^d)⁻¹ * ·) he
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero d (abs_ne_zero.mpr hp)),one_mul,← inv_pow] at h'
  exact h'

/-- Exact two-chart absolute determinant for the inherited normalized regular root.
The ordinary polynomial is fixed before the phase, the seed and the pivot. -/
theorem actual_strongAtlas_absolute_formulas (D : ℕ) (hD : 6≤D) :
    ∃ (g : Polynomial ℝ) (K : ℝ), g.eval 0 ≠ 0 ∧ g.natDegree ≤ tD D/2 ∧ 0<K ∧
      ∀ (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
        (a : NonconstantCoefficients D) (c : Tangent → ℝ)
        (Γ : CoefficientParameters D → ℝ) (Ω : Set (CoefficientParameters D)),
        IsOpen Ω → (a,0)∈Ω →
        ContDiffOn ℝ (2*D+3 : ℕ) Γ Ω →
        (∀ p ∈ Ω, normalAtParameter D p 1 (Γ p)=0) →
        (∀ p ∈ Ω, normalAtParameter D p 2 (Γ p)≠0) →
        ψ 0=0 → HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0 →
        ContDiffAt ℝ (2*D : ℕ) ψ 0 →
        c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
        ((fun t => Γ (a,t)) =ᶠ[𝓝 (0 : Tangent)] c) →
        let A := spatialTaylorCoeff 2 0 (c ∘ ψ)
        let b := spatialTaylorCoeff 1 1 (c ∘ ψ)
        let C := spatialTaylorCoeff 0 2 (c ∘ ψ)
        let p := normalAtParameter D (a,0) 2 0
        let J := |(tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det|^(chi D) *
          |p|⁻¹^((D-2)^2+2)
        |actualRetainedJacobian D hD false ψ Γ a| = J *
            |∑ j ∈ Finset.range (tD D/2+1), g.coeff j * (A*C)^j * b^(tD D-2*j)| ∧
        (b≠0 → |actualRetainedJacobian D hD false ψ Γ a| = J * |b^(tD D)*g.eval (A*C/b^2)|) ∧
        |actualRetainedJacobian D hD true ψ Γ a| = K * J * |A|^(tD D) := by
  let e0 := constantCompatibleGauge D hD false
  let e1 := constantCompatibleGauge D hD true
  obtain ⟨g,hg,hdegree,hpoly,hb⟩ := ordinary_quadraticAtlasDet_factor D hD e0
  obtain ⟨K,hk,hweight⟩ := weighted_quadraticAtlasDet_factor D hD e1
  refine ⟨g,|K|,hg,hdegree,abs_pos.mpr hk,?_⟩
  intro ψ M a c Γ Ω hΩ hBase hΓ hRoot hPivot hψ0 hψ1 hψ hc0 hc1 hc
  have hcΓ : Γ (a,0)=0 := hc.self_of_nhds.trans hc0
  have hp : normalAtParameter D (a,0) 2 0 ≠ 0 := by
    simpa only [hcΓ] using hPivot (a,0) hBase
  have hf (w : Bool) :=
    actual_strongAtlas_signed_formula D hD w ψ M a c Γ Ω hΩ hBase hΓ hRoot hPivot
      hψ0 hψ1 hψ hc0 hc1 hc
  have ho := abs_from_signed_pivot ((D-2)^2+2) _ _ _ hp (hf false)
  have hw := abs_from_signed_pivot ((D-2)^2+2) _ _ _ hp (hf true)
  dsimp only at ho hw ⊢
  rw [abs_mul,abs_pow] at ho hw
  refine ⟨?_,?_,?_⟩
  · rw [ho,hpoly]
    ring
  · intro h
    rw [ho,hb _ _ _ h]
    ring
  · rw [hw,hweight,abs_mul,abs_pow]
    ring

end PaperI.StrongAtlas
