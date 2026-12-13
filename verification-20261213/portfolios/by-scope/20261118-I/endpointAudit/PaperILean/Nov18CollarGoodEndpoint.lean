import PaperILean.Nov18CollarEndpoint
import PaperILean.CommonNullEndpointReadout

noncomputable section
namespace PaperI.CollarH3

open Set Filter FullParentCore StrongAtlasActualConstantColumn WideRibbon OrderMIncidence
open OrderMSlice CommonNullAssignment PaperII.QuarticConnection PaperII.EndpointRangesWhole
open scoped Topology ContDiff Matrix ENNReal

private abbrev Plane := BoundedCharacteristic.Plane

/-- Original graph, pivot and coefficient conditions on the open admissibility
sheet used for a parabolic collar. -/
structure NullSheetData {k : ℕ} (m : ℕ) (F : CoefficientSpace k)
    (E : Set Plane) (c d : Plane → ℝ) (P : ℝ) (pp sp : ℕ) : Prop where
  openE : IsOpen E
  smooth : ContDiffOn ℝ ∞ c E
  root : ∀ p∈E, originalNormalPhase F (m-1) ![c p,p.1,p.2]=0
  null : ∀ p∈E, graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0
  pivot_lower : ∀ p∈E, (P^pp)⁻¹≤|originalNormalPhase F m ![c p,p.1,p.2]|
  pivot_upper : ∀ p∈E, |originalNormalPhase F m ![c p,p.1,p.2]|≤P^pp
  coeff : ∀ p∈E, coefficientEuclideanNorm (originalUpperCoefficientPullback F (endpointFrame c d p))≤P^pp
  curvature_upper : ∀ p∈E, |graphYY c p|+|mixedCurvature c d p|≤P^sp
  mixed_lower : ∀ p∈E, (P^sp)⁻¹≤|mixedCurvature c d p|

theorem parabolic_eval_eq {ι : Type} [DecidableEq ι] {k N e es rate fs fd : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {E : Set Plane} {c d v : Plane → ℝ}
    {retain : Plane → Prop} {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (R : OriginalParabolicBandResult F P Λ δ U B N e es rate fs fd E c d v retain labels rep fixed route tag) :
    R.certificate.certificate.prepared.patch.evalAt = parabolicEval R.γ d v := by
  rw [R.certificate.patch_eq]
  rcases R.actual_route with ⟨z,_,hγ,hp⟩ | ⟨_,hp⟩
  · rw [hp,hγ]
    rfl
  · rw [hp]
    rfl

/-- The parameter in the source good set gives the exact same physical point
in the row equations, the candidate area, and the shear interval. -/
theorem parabolic_good_endpoint {ι : Type} [DecidableEq ι] {k m N e es rate fs fd : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {E : Set Plane} {c d v : Plane → ℝ}
    {retain : Plane → Prop} {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (R : OriginalParabolicBandResult F P Λ δ U B N e es rate fs fd E c d v retain labels rep fixed route tag)
    (hm : 2≤m) (hk : m+1≤k) (hP : 2≤P) (pp sp : ℕ) (D : NullSheetData m F E c d P pp sp)
    (i : ι) (hi : i∈labels) (q : Plane) (hq : q∈R.certificate.certificate.prepared.goodParam) :
    let p := parabolicEval R.γ d v q
    let g := fixedEndpointFrame (fixed i) c d p
    let J := originalUpperCoefficientPullback (originalUpperCoefficientPullback F (fixed i)) g
    let c' := originalGaussGraphPullback g (originalGaussGraphPullback (fixed i) (fun u : Tangent => c (u 0,u 1)))
    p∈R.certificate.certificate.prepared.goodPhysical ∧
      (∀ j, J (rowIndex .null hm hk j)=0) ∧ PhysicalEndpoint m J c' P pp sp ∧
      g 3 ∈ Icc (-(P^e*R.scale.L)) (P^e*R.scale.L) ∧
      (endpointHaarPair g).2 ∈ centerOfPlane '' parabolicEndpointCandidate P e R.scale.L := by
  let prep := R.certificate.certificate.prepared
  let p := parabolicEval R.γ d v q
  have hp : p ∈ prep.goodPhysical := by
    rw [prep.goodPhysical_eq,parabolic_eval_eq R]
    exact ⟨q,hq,rfl⟩
  have hr := prep.goodPhysical_subset hp
  have he := prep.inside hr
  have hNear : ∀ᶠ u in 𝓝 p, u∈E := D.openE.mem_nhds he
  have hz := physical_endpoint_at_anchor hm hk F (fixed i) c d p (by linarith) pp sp
    (D.smooth.contDiffAt (D.openE.mem_nhds he)) (hNear.mono (fun u hu => D.root u hu))
    (D.null p he) (D.pivot_lower p he) (D.pivot_upper p he) (D.coeff p he)
    (D.curvature_upper p he) (D.mixed_lower p he)
  have hpatch : p∈R.patch.region := R.certificate.patch_eq ▸ hr
  have ranges := R.certificate.fixed_ranges i hi p hpatch
  refine ⟨hp,hz.1,hz.2,abs_le.mp ranges.2.1,?_⟩
  let g := fixedEndpointFrame (fixed i) c d p
  have hmem := (original_parabolic_endpoint_factor R hP).1 i hi (show fixedEndpointProjection
    (fixed i) c d p ∈ fixedEndpointProjection (fixed i) c d '' R.patch.region from ⟨p,hpatch,rfl⟩)
  exact ⟨_,hmem,(endpointHaarPair_center g).symm⟩

end PaperI.CollarH3
