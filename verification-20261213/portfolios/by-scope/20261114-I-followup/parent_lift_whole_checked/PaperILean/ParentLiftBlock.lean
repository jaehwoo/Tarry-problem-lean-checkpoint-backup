import PaperILean.ParentLiftFullAtlas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section

namespace PaperI.ParentLift

open Set Filter Matrix
open scoped Topology
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DerivativeAtlasGraphParameter (GSpace gPart)
open DerivativeAtlasClosure (coordinateJacobian)

def graphParameters (k r : ℕ) (hrk : r≤k) :
    GSpace k r × Tangent →L[ℝ] CoefficientParameters (k-r) :=
  (ContinuousLinearMap.pi fun i : NonconstantIndex (k-r) =>
    ContinuousLinearMap.proj ((derivativeIndex k r hrk) i.val)).prodMap
      (ContinuousLinearMap.id ℝ Tangent)

private theorem tangent_matrixLinear (M : Tangent →L[ℝ] Tangent) :
    BinaryExternalJetTransport.matrixLinear (tangentialMatrix M) = M := by
  ext u i
  have hu : (∑ j : Fin 2, u j • (Pi.single j 1 : Tangent)) = u := by
    ext j
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  rw [BinaryExternalJetTransport.matrixLinear_apply]
  change (tangentialMatrix M *ᵥ u) i = M u i
  conv_rhs => rw [← hu]
  simp only [Matrix.mulVec, dotProduct, tangentialMatrix, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem tangent_det_nonzero (M : Tangent ≃L[ℝ] Tangent) :
    (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ≠ 0 := by
  have h : tangentialMatrix (M : Tangent →L[ℝ] Tangent) =
      LinearMap.toMatrix' M.toLinearEquiv.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    unfold tangentialMatrix
    exact congrArg (fun v : Tangent => M v i) (by ext q; simp [Pi.single_apply])
  rw [h,LinearMap.det_toMatrix']
  exact M.toLinearEquiv.isUnit_det'.ne_zero

theorem atlas_local_inverse {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → (I → ℝ)) (a : I → ℝ) (h : ContDiffAt ℝ 1 f a)
    (hj : (coordinateJacobian f a).det ≠ 0) :
    ∃ e : PartialHomeomorph (I → ℝ) (I → ℝ), a ∈ e.source ∧
      (e : (I → ℝ) → (I → ℝ)) = f := by
  let L := fderiv ℝ f a
  have hd : L.det ≠ 0 := by
    change LinearMap.det L.toLinearMap ≠ 0
    rw [← LinearMap.det_toMatrix', ← coordinateJacobian_eq_toMatrix f a (h.differentiableAt le_rfl)]
    exact hj
  let E := L.toContinuousLinearEquivOfDetNeZero hd
  have hs : HasStrictFDerivAt f (E : (I → ℝ) →L[ℝ] (I → ℝ)) a :=
    h.hasStrictFDerivAt le_rfl
  exact ⟨hs.toPartialHomeomorph f,hs.mem_toPartialHomeomorph_source,hs.toPartialHomeomorph_coe⟩

def quadraticDet (D : ℕ) (hD : 6≤D) (w : Bool) (A b C : ℝ) : ℝ :=
  atlasDet (constantCompatibleGauge D hD w)
    (substitutedRestrictionMatrix D w (quadraticCoordinates A b C))

def coefficientsInDegree (D : ℕ) : CoefficientSpace D ≃L[ℝ] NonconstantCoefficients D :=
  (LinearEquiv.funCongrLeft ℝ ℝ
    (StrongAtlasFixedQuotientInterfaces.nonconstantIndexEquiv D).symm).toContinuousLinearEquiv

private theorem parent_base {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (F : CoefficientSpace k) :
    let G := gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F)
    graphParameters k r hrk (G,0) = baseParameter (k-r) (derivativeCoeffEquiv k r hrk G) := by
  rfl

private theorem reduced_base (D : ℕ) (G : FullCoefficients D) :
    baseParameter D (zeroInsert (zeroIndex D) (dropConstant D G)) = baseParameter D G := by
  apply Prod.ext
  · funext i
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ _ i
  · rfl

theorem append_degree_atlas {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
    (hc0 : c 0=0) (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0)
    (hPivot : originalNormalPhase F (r+2) 0 ≠ 0)
    (hψ0 : ψ 0=0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ (2*(k-r) : ℕ) ψ 0) :
    ∃ (Γ : CoefficientParameters (k-r) → ℝ) (Ω : Set (CoefficientParameters (k-r))),
      let G := gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F)
      let Gfull := derivativeCoeffEquiv k r hrk G
      let ΓG := Γ ∘ graphParameters k r hrk
      let p := originalNormalPhase F (r+2) 0
      IsOpen Ω ∧ baseParameter (k-r) Gfull ∈ Ω ∧
      (∀ p∈Ω, normalAtParameter (k-r) p 1 (Γ p)=0 ∧
        normalAtParameter (k-r) p 2 (Γ p)≠0) ∧
      ((fun v => ΓG (G,v)) =ᶠ[𝓝 (0 : Tangent)] c) ∧
      (∀ w, actualOutput (k-r) w ψ Γ Gfull = actualOutputWithGraph (k-r) w ψ c Gfull) ∧
      ∀ w,
        let f := DerivativeAtlasClosure.parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) ΓG ψ
        ContDiffAt ℝ 1 f F ∧
        (-p)^((k-r-2)^2+2) * (coordinateJacobian f F).det =
          DerivativeAtlasClosure.normalizationConstant k r hr *
          quadraticDet (k-r) hD w (spatialTaylorCoeff 2 0 (c ∘ ψ))
            (spatialTaylorCoeff 1 1 (c ∘ ψ)) (spatialTaylorCoeff 0 2 (c ∘ ψ)) *
          (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ chi k := by
  let D := k-r
  let G := gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F)
  let Gfull := derivativeCoeffEquiv k r hrk G
  let a := dropConstant D Gfull
  have hRootG : ∀ᶠ v in 𝓝 (0 : Tangent), normalValue D Gfull 1 ![c v,v 0,v 1] = 0 := by
    filter_upwards [hRoot] with v hv
    exact (derivativeNormal k r hr hrk F 1 _).trans hv
  have hPivotG : normalValue D Gfull 2 0 ≠ 0 := by
    rw [derivativeNormal k r hr hrk F]
    exact hPivot
  obtain ⟨Γ,Ω,U,hΩ,hb,hΓ,hΓ0,hR,hP,hU,hU0,hUnique,hΓc⟩ :=
    actual_critical_graph_family D Gfull c hc0 hc1.continuousAt hRootG hPivotG
  let ΓG := Γ ∘ graphParameters k r hrk
  have hΓG : ((fun v => ΓG (G,v)) =ᶠ[𝓝 (0 : Tangent)] c) := hΓc
  refine ⟨Γ,Ω,hΩ,hb,fun p hp => ⟨hR p hp,hP p hp⟩,hΓG,fun w => actualOutput_eq_source_graph D w ψ Γ Gfull c
    hψ.continuousAt hψ0 hΓc,?_⟩
  intro w
  have hPP : normalAtParameter D (a,0) 2 0 = originalNormalPhase F (r+2) 0 := by
    unfold normalAtParameter
    rw [show (![0,(0:Tangent) 0,(0:Tangent) 1] : Fin 3 → ℝ)=0 by ext i; fin_cases i <;> rfl,
      normalValue_zeroInsert_drop D Gfull 2 (by decide),derivativeNormal k r hr hrk F]
  have hOrd : ((k+2 : ℕ) : WithTop ℕ∞) ≤ (2*D : ℕ) := by exact_mod_cast hord
  have hΓdiff : ContDiffAt ℝ (2*D+1 : ℕ) Γ (baseParameter D Gfull) :=
    (hΓ.contDiffAt (hΩ.mem_nhds hb)).of_le (by exact_mod_cast (show 2*D+1≤2*D+3 by omega))
  have hΓGdiff : ContDiffAt ℝ (k+2 : ℕ) ΓG (G,0) := by
    have ht : ((k+2 : ℕ) : WithTop ℕ∞) ≤ (2*D+1 : ℕ) :=
      hOrd.trans (by exact_mod_cast (show 2*D≤2*D+1 by omega))
    have hB : graphParameters k r hrk (G,0) = baseParameter D Gfull := parent_base hr hrk F
    exact (hB.symm ▸ hΓdiff.of_le ht).comp (G,0) (graphParameters k r hrk).contDiff.contDiffAt
  have hFull (P : FullCoefficients D) (hPbase : baseParameter D P = baseParameter D Gfull) :
      ContDiffAt ℝ 1 (actualOutput D w ψ Γ) P := by
    have hp : baseParameter D P ∈ Ω := hPbase.symm ▸ hb
    obtain ⟨v,hv0,hv,hd,he⟩ :=
      actualOutput_polynomial_seed_replacement D hD Γ ψ P Ω hΩ hp hΓ hψ hψ0
    have hj := actualOutput_joint_contDiffAt D hD w Γ v P hv0
      ((hv.of_le le_top).contDiffAt) (hPbase.symm ▸ hΓdiff)
    exact hj.congr_of_eventuallyEq (he w).symm
  have hf := hFull Gfull rfl
  have hzero := hFull (zeroInsert (zeroIndex D) a) (reduced_base D Gfull)
  have ha : ContDiffAt ℝ 1 (derivativeAtlas k r hrk hD w ψ Γ) G := by
    unfold derivativeAtlas squareFullOutput
    have h1 : ContDiffAt ℝ 1 (fun Q => actualOutput D w ψ Γ (derivativeCoeffEquiv k r hrk Q)) G :=
      hf.comp G (derivativeCoeffEquiv k r hrk).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1
        (fun Q => fullRowReindex D hD w (actualOutput D w ψ Γ (derivativeCoeffEquiv k r hrk Q))) G :=
      (fullRowReindex D hD w).contDiff.contDiffAt.comp G h1
    exact (derivativeCoeffEquiv k r hrk).symm.contDiff.contDiffAt.comp G h2
  have hM : HasFDerivAt ψ (BinaryExternalJetTransport.matrixLinear
      (tangentialMatrix (M : Tangent →L[ℝ] Tangent))) 0 := by
    rw [tangent_matrixLinear]
    exact hψ1
  refine ⟨DerivativeAtlasClosure.parentAtlas_contDiffAt hr _ ΓG ψ F ha hψ0
    (hψ.of_le hOrd) hΓGdiff,?_⟩
  have ht := DerivativeAtlasClosure.parentAtlas_determinant hr hrk _ ΓG ψ F
    (ha.differentiableAt le_rfl) hψ0 (hψ.of_le hOrd) hΓGdiff _ hM
  rw [derivativeAtlas_det k r hrk hD w ψ Γ G hf hzero] at ht
  have hs := actual_strongAtlas_signed_formula D hD w ψ M a c Γ Ω hΩ hb hΓ hR hP
    hψ0 hψ1 hψ hc0 hc1 hΓc
  dsimp only at hs
  rw [hPP] at hs
  rw [ht]
  rw [show chi k = chi D + ∑ j : Fin r, (k-j.val+2).choose 3 from (character_sum k r hrk).symm,
    pow_add]
  unfold quadraticDet
  calc
    _ = DerivativeAtlasClosure.normalizationConstant k r hr *
        ((-originalNormalPhase F (r+2) 0)^((D-2)^2+2) *
          actualRetainedJacobian D hD w ψ Γ a) *
        (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ (∑ j : Fin r, (k-j.val+2).choose 3) := by ring
    _ = _ := by rw [hs]; ring

end PaperI.ParentLift
