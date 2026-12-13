import PaperILean.GaussAtlasModelCondition
import PaperILean.GaussAtlasConstant
import PaperILean.GaussAtlasNormalization

/-! Uniform determinant at the actual affine quadratic comparison map. -/

noncomputable section
namespace PaperI.GaussAtlas

open StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete (Orders tau)
open Filter
open scoped Topology

/-- The affine-reference model stage, retaining the exact phase, all inputs,
and both actual implicit functions. The lower bound is inverse-polynomial
in the complete jet-conditioning parameter H. -/
theorem actual_affineGaussAtlas_conditioned (k : ℕ) (hk : 6 ≤ k) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ s : ℕ,
      ∀ (m : ℕ), 2 ≤ m → m ≤ k/2 →
      ∀ (F : FullCoefficients k) (f : Polynomial ℝ) (H r b d ℓ ℓz K A B C' : ℝ)
        (G : Tangent ≃L[ℝ] Tangent),
      (∀ x : ℝ, ∀ v : Tangent, normalValue k F 0 ![x,v 0,v 1] =
        f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K) →
      (∀ u : Tangent, physicalQuadratic r b d (G u) = MvPolynomial.eval u (quadraticGraph A B C')) →
      profileValue f K (m-1) = 0 → profileValue f K m ≠ 0 → r ≠ 0 →
      1 ≤ H → |A| ≤ H → |B| ≤ H → |C'| ≤ H → H⁻¹ ≤ |4*A*C'-B^2| → |profileValue f K m| ≤ H →
      let q := min ((8*H^2)⁻¹) ((2*H)⁻¹^tau k / (2*D*H^s))
      let err := H⁻¹^Fintype.card (Rows k) * min (q^tau k) ((2*H)⁻¹^tau k/2)
      ∃ (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ),
        Fintype.card (RetainedRows k w) = dimension k ∧
        C (F,0) = 0 ∧ Y (F,0) = 0 ∧
        ContDiffAt ℝ (2*k+3 : ℕ) C (F,0) ∧ ContDiffAt ℝ (2*k+2 : ℕ) Y (F,0) ∧
        (∀ᶠ q in 𝓝 (F,(0 : Tangent)), physicalScalar (m-1) C q = 0) ∧
        (∀ᶠ q in 𝓝 (F,(0 : Tangent)), graphDy C q.1 (sectionGaussY Y q.1 q.2) = q.2 0) ∧
        (∀ᶠ u in 𝓝 ((F,(0 : Tangent)),(0 : ℝ)), normalEquation k (m-1) u = 0 → u.2 = C u.1) ∧
        (∀ᶠ u in 𝓝 ((F,(0 : Tangent)),(0 : ℝ)), gaussEquation C u = 0 → u.2 = Y u.1) ∧
        fderiv ℝ (graphDy C F) 0 yDirection = r ∧
        ContDiffAt ℝ 1 (fullGaussAtlas k m w C Y (affineGaussSeed r b G) G) F ∧
        err ≤ |atlasDet (coefficientGauge k) (fullGaussJacobian k m w C Y (affineGaussSeed r b G) G F)| := by
  obtain ⟨D,hD,s,hMain⟩ := affineModel_conditioned k
  refine ⟨D,hD,s,?_⟩
  intro m hm hm' F f H r b d ℓ ℓz K A B C' G hF hQ hnz hκ hr hH hA hB hC hdet hκH
  let n : Orders k := ⟨m-1,by omega⟩
  have hn : n.val+1=m := by dsimp [n]; omega
  have hnp : 1 ≤ n.val := by dsimp [n]; omega
  obtain ⟨w,hw⟩ := hMain H A B C' (profileValue f K (n.val+1)) ℓ r (G.symm yDirection)
    (profileValue f K) n hH hA hB hC hdet (by rwa [hn]) (by rwa [hn]) hnp
  obtain ⟨C,Y,hC0,hY0,hCdiff,hYdiff,hCroot,hYroot,hCu,hYu,hR,hDiff,hJ⟩ :=
    model_fullGaussJacobian n rfl hnp (by omega : 1 ≤ k) w F f r b d ℓ ℓz K A B C' G hF hQ hnz
      (by rwa [hn]) hr
  exact ⟨w,C,Y,retainedRows_card k w,hC0,hY0,hCdiff,hYdiff,hCroot,hYroot,hCu,hYu,hR,hDiff,hJ.symm ▸ hw⟩

end PaperI.GaussAtlas
