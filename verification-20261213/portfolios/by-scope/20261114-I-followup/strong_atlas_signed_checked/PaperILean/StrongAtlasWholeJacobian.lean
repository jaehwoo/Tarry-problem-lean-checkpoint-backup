import PaperILean.StrongAtlasLeadCoordinates
import PaperILean.StrongAtlasExternalCharacter
import PaperILean.StrongAtlasReducedMap
import PaperILean.StrongAtlasQuadraticDeterminant

noncomputable section

namespace PaperI.StrongAtlas

open Filter MvPolynomial Matrix
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)

def actualRetainedJacobian (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D) : ℝ :=
  ((LinearMap.toMatrix' (fderiv ℝ (retainedActualOutput D w ψ Γ) a).toLinearMap).submatrix
    (outputComplementEquiv w D hD) id).det

private theorem toIdentitySeed (n : ℕ) (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
    (hψ0 : ψ 0=0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ n ψ 0) :
    let z := fun u => M.symm (ψ u)
    z 0 = 0 ∧ HasFDerivAt z (ContinuousLinearMap.id ℝ Tangent) 0 ∧
      ContDiffAt ℝ n z 0 ∧ ∀ u, M (z u) = ψ u := by
  dsimp only
  refine ⟨by simp [hψ0],?_,M.symm.contDiff.contDiffAt.comp 0 hψ,fun u => M.apply_symm_apply _⟩
  have h := (M.symm : Tangent →L[ℝ] Tangent).hasFDerivAt.comp 0 hψ1
  have he : (M.symm : Tangent →L[ℝ] Tangent).comp (M : Tangent →L[ℝ] Tangent) =
      ContinuousLinearMap.id ℝ Tangent := by ext; simp
  rwa [he] at h

private theorem actual_joint_graph_flat (D : ℕ) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D) (c : Tangent → ℝ)
    (hψ0 : ψ 0=0) (hψ : ContinuousAt ψ 0)
    (hψd : DifferentiableAt ℝ ψ 0)
    (hc0 : c 0=0) (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hc : (fun v => Γ (dropConstant D F,v)) =ᶠ[𝓝 (0 : Tangent)] c) :
    graphInSeed D ψ Γ F 0 = 0 ∧ fderiv ℝ (graphInSeed D ψ Γ F) 0 = 0 := by
  have hp : Tendsto ψ (𝓝 (0 : Tangent)) (𝓝 (0 : Tangent)) := by
    simpa only [ContinuousAt,hψ0] using hψ
  have he : graphInSeed D ψ Γ F =ᶠ[𝓝 (0 : Tangent)] c ∘ ψ := hc.comp_tendsto hp
  refine ⟨he.self_of_nhds.trans (by simp [hψ0,hc0]),?_⟩
  rw [he.fderiv_eq]
  have hc' : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) (ψ 0) := hψ0.symm ▸ hc1
  simpa only [ContinuousLinearMap.zero_comp] using (hc'.comp 0 hψd.hasFDerivAt).fderiv

private theorem substitutedRestriction_actual_leading (D : ℕ) (hD : 6≤D) (w : Bool)
    (e : SelectedRow w D ≃ IteratedNormalFiltrationBasis.FullIndex D)
    (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
    (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D)
    (hψ0 : ψ 0=0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (baseParameter D F))
    (hg0 : graphInSeed D ψ Γ F 0 = 0)
    (hg1 : fderiv ℝ (graphInSeed D ψ Γ F) 0 = 0) :
    let g := graphInSeed D ψ Γ F
    let q := fun a => tangentTaylorPolynomial (2*D) (fun u => physicalCoordinates D Γ ψ F u a)
    atlasDet e (substitutedRestrictionMatrix D w q) =
      atlasDet e (substitutedRestrictionMatrix D w (quadraticCoordinates
        (spatialTaylorCoeff 2 0 g) (spatialTaylorCoeff 1 1 g) (spatialTaylorCoeff 0 2 g))) *
      (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ chi D := by
  dsimp only
  let g := graphInSeed D ψ Γ F
  let z := fun u => M.symm (ψ u)
  obtain ⟨hz0,hz1,hz,hzψ⟩ := toIdentitySeed (2*D) ψ M hψ0 hψ1 hψ
  let Q := fun a : Fin 3 => tangentTaylorPolynomial (2*D) (fun u =>
    (![g u,z u 0,z u 1] : Fin 3 → ℝ) a)
  have hGxy := graphInSeed_joint_contDiffAt D (2*D) F Γ ψ hψ0 hψ hΓ
  have hg : ContDiffAt ℝ (2*D : ℕ) g 0 :=
    hGxy.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have heq : physicalComposeCoordinates (M : Tangent →L[ℝ] Tangent) Q =
      (fun a => tangentTaylorPolynomial (2*D) (fun u => physicalCoordinates D Γ ψ F u a)) := by
    have h := tangentTaylor_physicalCompose (2*D) (M : Tangent →L[ℝ] Tangent) g z hz
    dsimp only at h
    have hL : ∀ u, (M : Tangent →L[ℝ] Tangent) (z u) = ψ u := hzψ
    simpa only [hL,Q,g,physicalCoordinates] using h
  rw [← heq,restrictionDet_physicalCompose]
  rw [actualTaylor_leading_grades D hD w e g z hg hg0 hg1 hz hz0 hz1]

private theorem retainedActualOutput_seed_congr (D : ℕ) (w : Bool)
    (ψ v : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D)
    (h : actualOutput D w v Γ =ᶠ[𝓝 (zeroInsert (zeroIndex D) a)] actualOutput D w ψ Γ) :
    retainedActualOutput D w v Γ =ᶠ[𝓝 a] retainedActualOutput D w ψ Γ := by
  have hlin : ContinuousAt (fun a : NonconstantCoefficients D => zeroInsert (zeroIndex D) a) a := by
    have he : (zeroInsertContinuous D : NonconstantCoefficients D → FullCoefficients D) =
        (fun u => zeroInsert (zeroIndex D) u) := funext (zeroInsertContinuous_apply D)
    rw [← he]
    exact (zeroInsertContinuous D).continuous.continuousAt
  filter_upwards [hlin.eventually h] with b hb
  funext row
  exact congrFun hb row.val

theorem actual_strongAtlas_signed_formula (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
    (a : NonconstantCoefficients D) (c : Tangent → ℝ)
    (Γ : CoefficientParameters D → ℝ) (Ω : Set (CoefficientParameters D))
    (hΩ : IsOpen Ω) (hbase : (a,0)∈Ω)
    (hΓ : ContDiffOn ℝ (2*D+3 : ℕ) Γ Ω)
    (hRoot : ∀ p ∈ Ω, normalAtParameter D p 1 (Γ p) = 0)
    (hPivot : ∀ p ∈ Ω, normalAtParameter D p 2 (Γ p) ≠ 0)
    (hψ0 : ψ 0=0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0)
    (hc0 : c 0=0) (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hc : (fun t => Γ (a,t)) =ᶠ[𝓝 (0 : Tangent)] c) :
    let g := c ∘ ψ
    let pivot := normalAtParameter D (a,0) 2 0
    (-pivot)^((D-2)^2+2) * actualRetainedJacobian D hD w ψ Γ a =
      atlasDet (constantCompatibleGauge D hD w)
        (substitutedRestrictionMatrix D w (quadraticCoordinates
          (spatialTaylorCoeff 2 0 g) (spatialTaylorCoeff 1 1 g) (spatialTaylorCoeff 0 2 g))) *
      (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ chi D := by
  classical
  dsimp only
  let F := zeroInsert (zeroIndex D) a
  let e := constantCompatibleGauge D hD w
  have hd : dropConstant D F = a := by
    funext j
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ a j
  have hb : baseParameter D F ∈ Ω := by simpa only [baseParameter,hd] using hbase
  let v : Tangent → Tangent := fun u i =>
    eval u (tangentTaylorPolynomial (2*D) (fun x => ψ x i))
  obtain ⟨hv0,hv,ht⟩ := jet_representative_pi (2*D) ψ hψ
  have hv0' : v 0=0 := hv0.trans hψ0
  have hvD : fderiv ℝ v 0 = fderiv ℝ ψ 0 := by
    ext u i
    have h := congrArg (fun T : Tangent[×1]→L[ℝ] Tangent => T (fun _ => u) i)
      (ht 1 (by omega))
    simpa only [iteratedFDeriv_one_apply] using h
  have hv1 : HasFDerivAt v (M : Tangent →L[ℝ] Tangent) 0 := by
    rw [← hψ1.fderiv,← hvD]
    exact ((hv.differentiable (by simp)).differentiableAt : DifferentiableAt ℝ v 0).hasFDerivAt
  have hEq := actualOutput_seed_jet_germ D hD w Γ ψ v F Ω hΩ hb hΓ hψ
    (hv.of_le le_top).contDiffAt hψ0 hv0 ht
  have hN : ((2*D+1 : ℕ) : WithTop ℕ∞) ≤ (2*D+3 : ℕ) := by exact_mod_cast (show 2*D+1 ≤ 2*D+3 by omega)
  have hM : ((2*D : ℕ) : WithTop ℕ∞) ≤ (2*D+1 : ℕ) := by exact_mod_cast (show 2*D ≤ 2*D+1 by omega)
  have hvH : ContDiffAt ℝ (2*D+1 : ℕ) v 0 := (hv.of_le le_top).contDiffAt
  have hΓH := hΓ.of_le hN
  have hΓ' := hΓH.contDiffAt (hΩ.mem_nhds hb)
  have hT := actualOutput_joint_contDiffAt D hD w Γ v F hv0' hvH hΓ'
  have hs := movingJacobian_eliminate_det D hD w e Γ v F Ω hΩ hb hΓH hRoot hPivot hvH hv0'
  rw [strong_atlas_graph_row_card w D hD] at hs
  rw [retainedActualOutput_det D hD w v Γ a hT] at hs
  have hcΓ : (fun t => Γ (dropConstant D F,t)) =ᶠ[𝓝 (0 : Tangent)] c := by simpa only [hd] using hc
  obtain ⟨hg0,hg1⟩ := actual_joint_graph_flat D v Γ F c hv0' hv.continuous.continuousAt
    hv1.differentiableAt hc0 hc1 hcΓ
  have hq := substitutedRestriction_actual_leading D hD w e v M Γ F hv0' hv1 (hvH.of_le hM)
    (hΓ'.of_le hM) hg0 hg1
  dsimp only at hq
  dsimp only at hs
  rw [hq] at hs
  have hP : scalarInSeed D v Γ F 2 0 = normalAtParameter D (a,0) 2 0 := by
    unfold scalarInSeed
    rw [hv0',hg0]
    rfl
  rw [hP] at hs
  have hj : actualRetainedJacobian D hD w v Γ a = actualRetainedJacobian D hD w ψ Γ a := by
    unfold actualRetainedJacobian
    rw [(retainedActualOutput_seed_congr D w ψ v Γ a hEq).fderiv_eq]
  change (-normalAtParameter D (a,0) 2 0)^((D-2)^2+2) *
    actualRetainedJacobian D hD w v Γ a = _ at hs
  rw [hj] at hs
  have he (i j : ℕ) (hn : i+j≤2*D) :
      spatialTaylorCoeff i j (graphInSeed D v Γ F) = spatialTaylorCoeff i j (c ∘ ψ) := by
    have hvc : Tendsto v (𝓝 (0 : Tangent)) (𝓝 (0 : Tangent)) := by
      have hd : ContinuousAt v (0 : Tangent) := hv.continuous.continuousAt
      simpa only [ContinuousAt,hv0'] using hd
    have hcψ : ContDiffAt ℝ (2*D : ℕ) c (ψ 0) := by
      have hcg := graphInSeed_contDiffAt D id Γ F Ω hΩ hb hΓ contDiffAt_id rfl
      exact (hψ0.symm ▸ hcg.congr_of_eventuallyEq hcΓ.symm)
    have hg : graphInSeed D v Γ F =ᶠ[𝓝 (0 : Tangent)] c ∘ v := hcΓ.comp_tendsto hvc
    rw [spatialTaylorCoeff_eq_of_germ _ _ hg]
    unfold spatialTaylorCoeff
    rw [jet_comp_of_representatives hn hψ (hv.of_le le_top).contDiffAt hcψ hv0 ht]
  rw [he 2 0 (by omega),he 1 1 (by omega),he 0 2 (by omega)] at hs
  exact hs

end PaperI.StrongAtlas
