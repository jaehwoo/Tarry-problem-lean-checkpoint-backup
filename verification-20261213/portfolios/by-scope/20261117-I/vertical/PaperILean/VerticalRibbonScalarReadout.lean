import PaperILean.OriginalWideRibbonPhaseCovariance
import PaperILean.NullSliceNativeAtlases

/-! Read the scalar rows of the same fixed vertical atlas used to restore and
remove the four physical graph rows. The derivative-phase constant is retained
at higher parent order. -/

noncomputable section
namespace PaperI.VerticalRibbon

open Filter PaperI.WideRibbon
open scoped Topology Matrix
open PaperI.NullSlice PaperI.ParentLift PaperI.StrongAtlas PaperI.StrongAtlasActualConstantColumn
open PaperI.StrongAtlasFixedInjectivity
open PaperI.StrongAtlasFixedQuotient (outputComplementEquiv)
open PaperI.StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open PaperI.StrongAtlasFixedQuotientAlgebra (zeroInsert)
open PaperI.DerivativeAtlasClosure (parentAtlas appendedMap lowerReadout firstProjection_apply)
open PaperI.DerivativeAtlasGraphParameter (gPart parentCoefficients lowerScalar)
open PaperI.DerivativeAtlasLayerIndex (tangentExponent)
open PaperI.DifferentiationCoefficientChange (coefficientChangeEquiv rowEquiv HIndex)

def baseVerticalRows (w : Bool) (D : ℕ) (hD : 6≤D) : MonomialIndex D ≃ RetainedRows w D :=
  (nonconstantIndexEquiv D).trans (outputComplementEquiv w D hD)

def liftedVerticalRows (w : Bool) (k r : ℕ) (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) :
    MonomialIndex k ≃ (SelectedRow w (k-r) ⊕ HIndex k r) :=
  (rowEquiv k r hr).trans (Equiv.sumCongr
    ((derivativeIndex k r hrk).symm.trans (constantCompatibleGauge (k-r) hD w).symm) (Equiv.refl _))

theorem base_vertical_readout {D : ℕ} (hD : 6≤D) (w : Bool) (F : CoefficientSpace D)
    (c : Tangent → ℝ) (ψ : Tangent → Tangent)
    (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0=0)
    (hRoot : (fun v => centeredGraphRoot D (coefficientsInDegree D F,v)) =ᶠ[𝓝 (0:Tangent)] c)
    (row : RetainedRows w D) (hrow : row.val.val.1≠1) :
    baseAtlas D hD w ψ (centeredGraphRoot D) F ((baseVerticalRows w D hD).symm row) =
      spatialTaylorCoeff row.val.val.2.1 row.val.val.2.2
        (graphRestriction F c row.val.val.1 ∘ ψ) := by
  let a := coefficientsInDegree D F
  let Ffull := zeroInsert (zeroIndex D) a
  have hDrop : dropConstant D Ffull = a := by
    funext j
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ _ _
  have hG : (fun v => centeredGraphRoot D (dropConstant D Ffull,v)) =ᶠ[𝓝 (0:Tangent)] c := by
    rwa [hDrop]
  have hActual := actualOutput_eq_source_graph D w ψ (centeredGraphRoot D) Ffull c hψ hψ0 hG
  change (retainedActualOutput D w ψ (centeredGraphRoot D) a)
      ((baseVerticalRows w D hD) ((baseVerticalRows w D hD).symm row)) = _
  rw [Equiv.apply_symm_apply]
  unfold retainedActualOutput
  change actualOutput D w ψ (centeredGraphRoot D) Ffull row.val = _
  rw [hActual]
  unfold actualOutputWithGraph
  rw [if_neg hrow]
  congr 1
  funext v
  exact baseNormal D F row.val.val.1 _

theorem lifted_vertical_readout {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (w : Bool)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (ψ : Tangent → Tangent)
    (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0=0)
    (hRoot : (fun v => (centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk) (F,v)) =ᶠ[𝓝 (0:Tangent)] c)
    (row : SelectedRow w (k-r)) (hrow : row.val.1≠1) :
    let Γ := centeredGraphRoot (k-r)
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
    raw F ((liftedVerticalRows w k r hr hrk hD).symm (.inl row)) =
      spatialTaylorCoeff row.val.2.1 row.val.2.2
        (graphRestriction F c (r+row.val.1) ∘ ψ) := by
  dsimp only
  let D := k-r
  let Γ := centeredGraphRoot D
  let Y := coefficientChangeEquiv k r hr F
  let G := gPart Y
  let Ffull := derivativeCoeffEquiv k r hrk G
  have hG : (fun v => Γ (dropConstant D Ffull,v)) =ᶠ[𝓝 (0:Tangent)] c := hRoot
  have hActual := actualOutput_eq_source_graph D w ψ Γ Ffull c hψ hψ0 hG
  have hE : rowEquiv k r hr ((liftedVerticalRows w k r hr hrk hD).symm (.inl row)) =
      .inl (derivativeIndex k r hrk (constantCompatibleGauge D hD w row)) := by
    simp only [liftedVerticalRows,Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
      Equiv.symm_symm]
    rfl
  unfold parentAtlas
  rw [hE]
  change actualOutput D w ψ Γ Ffull ((constantCompatibleGauge D hD w).symm
    ((derivativeIndex k r hrk).symm (derivativeIndex k r hrk (constantCompatibleGauge D hD w row)))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,hActual]
  unfold actualOutputWithGraph
  rw [if_neg hrow]
  congr 1
  funext v
  exact derivativeNormal k r hr hrk F row.val.1 _

theorem lifted_vertical_lower_readout {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (w : Bool)
    (F : CoefficientSpace k) (ψ : Tangent → Tangent) (row : HIndex k r) :
    let Γ := centeredGraphRoot (k-r)
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
    let c := fun v => (Γ ∘ liftedParentParameters k r hr hrk) (F,v)
    raw F ((liftedVerticalRows w k r hr hrk hD).symm (.inr row)) =
      BinaryExternalJetTransport.jetCoeff (tangentExponent row) (graphRestriction F c (row.val 0) ∘ ψ) := by
  dsimp only
  have hE : rowEquiv k r hr ((liftedVerticalRows w k r hr hrk hD).symm (.inr row)) = .inr row := by
    simp only [liftedVerticalRows,Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.sumCongr_symm,
      Equiv.sumCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Sum.map_inr]
  unfold parentAtlas
  rw [hE]
  change BinaryExternalJetTransport.jetCoeff (tangentExponent row) (lowerScalar k r hr _ ψ _
    (coefficientChangeEquiv k r hr F)) = _
  congr 1
  funext v
  unfold lowerScalar graphRestriction parentCoefficients
  rw [LinearEquiv.symm_apply_apply]
  rfl

end PaperI.VerticalRibbon
