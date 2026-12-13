import PaperILean.NullSliceGraphJetOriginal
import PaperILean.RawJetUniformBounds

/-! Original-coordinate graph intervals for the actual parent phase.
The estimates depend polynomially on the full parent coefficient norm
and on the reciprocal normal pivot, uniformly in both ribbon lengths. -/

noncomputable section
namespace PaperI.NullSlice

open Filter
open scoped Topology ContDiff
open ParentLift
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open DerivativeAtlasGraphParameter (GSpace gPart)
open DerivativeAtlasClosure (firstProjection)
open DifferentiationCoefficientChange (coefficientChangeEquiv)

private theorem parentGraph_rowBound_of_degreeMap {k D m : ℕ} (hm : 2≤m)
    (L : CoefficientSpace k →L[ℝ] FullCoefficients D)
    (hQ : ∀ F x, normalValue D (L F) 1 x = originalNormalPhase F (m-1) x)
    (hPivot : ∀ F x, normalValue D (L F) 2 x = originalNormalPhase F m x)
    (i j : ℕ) (hij : i+j ≤ 2*D+2) :
    ∃ C : ℝ, 1≤C ∧ ∀ M : ℝ, 1≤M → ∀ F : CoefficientSpace k,
      coefficientEuclideanNorm F ≤ M →
      originalNormalPhase F m 0 ≠ 0 → |(originalNormalPhase F m 0)⁻¹| ≤ M →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1] = 0) →
      |spatialTaylorCoeff i j c| ≤ C * M^(2*(i+j)) := by
  obtain ⟨C,hC,hCb⟩ := normalizedGraph_fullDegree_rowBound D i j hij
  let A := max 1 ‖L‖
  have hA : 1≤A := le_max_left _ _
  have hLa : ‖L‖≤A := le_max_right _ _
  refine ⟨C*A^(2*(i+j)),one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA),?_⟩
  intro M hM F hF hκ hκinv c hc0 hc1 hRoot
  let κ := originalNormalPhase F m 0
  have hM' : 1≤A*M := one_le_mul_of_one_le_of_one_le hA hM
  have hM0 : 0≤M := zero_le_one.trans hM
  have hκ' : |κ⁻¹|≤A*M := hκinv.trans (le_mul_of_one_le_left hM0 hA)
  have hF' : ‖F‖≤M := (coefficient_pi_norm_le_euclidean F).trans hF
  have hLF (e) : |L F e|≤A*M := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (L F) e).trans ((L.le_opNorm F).trans
      (mul_le_mul hLa hF' (norm_nonneg _) (zero_le_one.trans hA)))
  have hRG : ∀ᶠ v in 𝓝 (0:Tangent), normalValue D (L F) 1 ![c v,v 0,v 1] = 0 := by
    filter_upwards [hRoot] with v hv
    rw [hQ]
    exact hv
  have hk : originalNormalPhase F ((m-1)+1) ![c (0:Tangent),(0:Tangent) 0,(0:Tangent) 1] ≠ 0 := by
    rwa [hc0,physical_origin_vector,show m-1+1=m by omega]
  have hcs := originalNormalPhase_same_graph_smooth F (m-1) c 0 hc1.continuousAt hRoot hk
  have hc : ContDiffAt ℝ (i+j : ℕ) c 0 :=
    hcs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have h := hCb (L F) κ (A*M) hM' hκ hκ' hLF (hPivot F 0) c hc0 hc1 hc hRG
  rwa [mul_pow,← mul_assoc] at h

theorem baseParent_originalGraph_rowBound (k i j : ℕ) (hij : i+j ≤ 2*k+2) :
    ∃ C : ℝ, 1≤C ∧ ∀ M : ℝ, 1≤M → ∀ F : CoefficientSpace k,
      coefficientEuclideanNorm F ≤ M →
      originalNormalPhase F 2 0 ≠ 0 → |(originalNormalPhase F 2 0)⁻¹| ≤ M →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1] = 0) →
      |spatialTaylorCoeff i j c| ≤ C * M^(2*(i+j)) := by
  let L := (zeroInsertContinuous k).comp (coefficientsInDegree k).toContinuousLinearMap
  have h (F : CoefficientSpace k) (n : ℕ) (x : PhysicalSpace) :
      normalValue k (L F) n x = originalNormalPhase F n x := by
    change normalValue k (zeroInsertContinuous k (coefficientsInDegree k F)) n x = _
    rw [zeroInsertContinuous_apply,baseNormal]
  exact parentGraph_rowBound_of_degreeMap (m:=2) (by decide) L (fun F x => h F 1 x)
    (fun F x => h F 2 x) i j hij

theorem liftedParent_originalGraph_rowBound {k r : ℕ} (hr : 1≤r) (hrk : r≤k)
    (i j : ℕ) (hij : i+j ≤ 2*(k-r)+2) :
    ∃ C : ℝ, 1≤C ∧ ∀ M : ℝ, 1≤M → ∀ F : CoefficientSpace k,
      coefficientEuclideanNorm F ≤ M →
      originalNormalPhase F (r+2) 0 ≠ 0 → |(originalNormalPhase F (r+2) 0)⁻¹| ≤ M →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0) →
      |spatialTaylorCoeff i j c| ≤ C * M^(2*(i+j)) := by
  let L := (derivativeCoeffEquiv k r hrk).toContinuousLinearMap.comp
    ((firstProjection : DerivativeAtlasGraphParameter.Coordinates k r →L[ℝ] GSpace k r).comp
      (coefficientChangeEquiv k r hr).toContinuousLinearEquiv.toContinuousLinearMap)
  have he : r+2-1=r+1 := by omega
  exact parentGraph_rowBound_of_degreeMap (m:=r+2) (by omega) L
    (fun F x => by rw [he]; exact derivativeNormal k r hr hrk F 1 x)
    (fun F x => derivativeNormal k r hr hrk F 2 x) i j hij

end PaperI.NullSlice
