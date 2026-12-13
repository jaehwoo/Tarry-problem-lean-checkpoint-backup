import PaperILean.NullSliceParentGraph

/-! I2294's exact determinants on the canonical normalized root map,
including the positive-order derivative critical-value constant. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Matrix
open scoped Topology
open ParentLift StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open DerivativeAtlasClosure (parentAtlas coordinateJacobian)
open DerivativeAtlasGraphParameter (gPart)
open DifferentiationCoefficientChange (coefficientChangeEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open StrongAtlasFixedQuotient (outputComplementEquiv)

theorem centeredBase_atlas_signed {k : ℕ} (hk : 6≤k)
    (w : Bool) (F : CoefficientSpace k) (c : Tangent → ℝ) (ψ : Tangent → Tangent)
    (M : Tangent ≃L[ℝ] Tangent) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F 2 0 ≠ 0)
    (hψ0 : ψ 0=0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0) :
    let Γ := centeredGraphRoot k
    let raw := baseAtlas k hk w ψ Γ
    ContDiffAt ℝ 1 raw F ∧
      (-originalNormalPhase F 2 0)^((k-2)^2+2) * (coordinateJacobian raw F).det =
        quadraticDet k hk w (spatialTaylorCoeff 2 0 (c ∘ ψ))
          (spatialTaylorCoeff 1 1 (c ∘ ψ)) (spatialTaylorCoeff 0 2 (c ∘ ψ)) *
        (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ chi k := by
  dsimp only
  let a := coefficientsInDegree k F
  let Γ := centeredGraphRoot k
  have hR : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter k (a,v) 1 (c v) = 0 := by
    filter_upwards [hRoot] with v hv
    exact (baseParentParameters_phase k F v 1 (c v)).trans hv
  have hP : normalAtParameter k (a,0) 2 0 = originalNormalPhase F 2 0 :=
    by simpa only [physical_origin_vector] using baseParentParameters_phase k F 0 2 0
  obtain ⟨_,hd,hs⟩ := centeredDegree_atlas_signed hk w ψ M hψ0 hψ1 hψ a c hc0 hc1 hR
    (hP.symm ▸ hκ)
  let E := (LinearEquiv.funCongrLeft ℝ ℝ (outputComplementEquiv w k hk)).toContinuousLinearEquiv
  have hd' : ContDiffAt ℝ 1 (retainedSquare k hk w ψ Γ) a :=
    E.contDiff.contDiffAt.comp a hd
  refine ⟨(coefficientsInDegree k).symm.contDiff.contDiffAt.comp F
    (hd'.comp F (coefficientsInDegree k).contDiff.contDiffAt),?_⟩
  have hg := coordinateJacobian_reindex (nonconstantIndexEquiv k).symm (retainedSquare k hk w ψ Γ)
    F (hd'.differentiableAt le_rfl)
  change (coordinateJacobian (baseAtlas k hk w ψ Γ) F).det =
    (coordinateJacobian (retainedSquare k hk w ψ Γ) a).det at hg
  rw [hg,retainedSquare_det k hk w ψ Γ a hd,← hP]
  exact hs

private theorem matrixLinear_tangential (M : Tangent →L[ℝ] Tangent) :
    BinaryExternalJetTransport.matrixLinear (tangentialMatrix M) = M := by
  ext v i
  have hv : (∑ j : Fin 2, v j • (Pi.single j 1 : Tangent)) = v := by
    ext j
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  rw [BinaryExternalJetTransport.matrixLinear_apply]
  change (tangentialMatrix M *ᵥ v) i = M v i
  conv_rhs => rw [← hv]
  simp only [Matrix.mulVec,dotProduct,tangentialMatrix,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem centeredLifted_atlas_signed {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2 ≤ 2*(k-r)) (w : Bool)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (ψ : Tangent → Tangent)
    (M : Tangent ≃L[ℝ] Tangent) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F (r+2) 0 ≠ 0)
    (hψ0 : ψ 0=0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ (2*(k-r)+1 : ℕ) ψ 0) :
    let D := k-r
    let Γ := centeredGraphRoot D
    let A := derivativeAtlas k r hrk hD w ψ Γ
    let ΓG := Γ ∘ graphParameters k r hrk
    let raw := parentAtlas k r hr A ΓG ψ
    ContDiffAt ℝ 1 raw F ∧
      (-originalNormalPhase F (r+2) 0)^((D-2)^2+2) * (coordinateJacobian raw F).det =
        DerivativeAtlasClosure.normalizationConstant k r hr *
        quadraticDet D hD w (spatialTaylorCoeff 2 0 (c ∘ ψ))
          (spatialTaylorCoeff 1 1 (c ∘ ψ)) (spatialTaylorCoeff 0 2 (c ∘ ψ)) *
        (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ chi k := by
  dsimp only
  let D := k-r
  let Γ := centeredGraphRoot D
  let G := gPart (coefficientChangeEquiv k r hr F)
  let Gfull := derivativeCoeffEquiv k r hrk G
  let a := dropConstant D Gfull
  let ΓG := Γ ∘ graphParameters k r hrk
  let A := derivativeAtlas k r hrk hD w ψ Γ
  have hR : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter D (a,v) 1 (c v) = 0 := by
    filter_upwards [hRoot] with v hv
    exact (liftedParentParameters_phase k r hr hrk F v 1 (by decide) (c v)).trans hv
  have hP : normalAtParameter D (a,0) 2 0 = originalNormalPhase F (r+2) 0 :=
    by simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 2 (by decide) 0
  obtain ⟨hd,_,hs⟩ := centeredDegree_atlas_signed hD w ψ M hψ0 hψ1 hψ a c hc0 hc1 hR
    (hP.symm ▸ hκ)
  have hFull := hd Gfull rfl
  have hDrop : dropConstant D (zeroInsert (zeroIndex D) a) = a := by
    funext j
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ _ _
  have hA : ContDiffAt ℝ 1 A G := by
    unfold A derivativeAtlas squareFullOutput
    exact (derivativeCoeffEquiv k r hrk).symm.contDiff.contDiffAt.comp G
      ((fullRowReindex D hD w).contDiff.contDiffAt.comp G
        (hFull.comp G (derivativeCoeffEquiv k r hrk).contDiff.contDiffAt))
  have hΓbase : ContDiffAt ℝ (2*D+3 : ℕ) Γ (a,0) := by
    obtain ⟨Ω,hΩ,ha,hΓ,_,_⟩ := centeredGraphRoot_open_data a c hc0 hc1.continuousAt hR (hP.symm ▸ hκ)
    exact hΓ.contDiffAt (hΩ.mem_nhds ha)
  have hψ' : ContDiffAt ℝ (k+2 : ℕ) ψ 0 :=
    hψ.of_le (by exact_mod_cast (hord.trans (Nat.le_succ (2*(k-r)))))
  have hle : ((k+2 : ℕ) : WithTop ℕ∞) ≤ (2*D+3 : ℕ) := by
    exact_mod_cast (hord.trans (show 2*(k-r) ≤ 2*(k-r)+3 by omega))
  have hΓ' : ContDiffAt ℝ (k+2 : ℕ) ΓG (G,0) :=
    (hΓbase.of_le hle).comp (G,0) (graphParameters k r hrk).contDiff.contDiffAt
  have hM : HasFDerivAt ψ (BinaryExternalJetTransport.matrixLinear
      (tangentialMatrix (M : Tangent →L[ℝ] Tangent))) 0 := by
    rw [matrixLinear_tangential]
    exact hψ1
  refine ⟨DerivativeAtlasClosure.parentAtlas_contDiffAt hr A ΓG ψ F hA hψ0 hψ' hΓ',?_⟩
  have ht := DerivativeAtlasClosure.parentAtlas_determinant hr hrk A ΓG ψ F
    (hA.differentiableAt le_rfl) hψ0 hψ' hΓ' _ hM
  rw [show (coordinateJacobian A G).det = actualRetainedJacobian D hD w ψ Γ a from
    derivativeAtlas_det k r hrk hD w ψ Γ G hFull (hd _ hDrop)] at ht
  rw [ht,show chi k = chi D + ∑ j : Fin r, (k-j.val+2).choose 3 from (character_sum k r hrk).symm,
    pow_add,← hP]
  have hb := congrArg (fun x : ℝ => DerivativeAtlasClosure.normalizationConstant k r hr * x *
    (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ (∑ j : Fin r, (k-j.val+2).choose 3)) hs
  linear_combination hb

end PaperI.NullSlice
