import PaperILean.NullSliceNativeAtlases
import PaperILean.NullSliceVerticalRows

/-! The graph outputs occupy specified slots of the actual square atlas on
both ordinary and weighted charts. The external coordinates are fixed and
may put the longitudinal variable first. -/

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set
open scoped Topology
open NullSlice ParentLift StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DerivativeAtlasClosure (parentAtlas appendedMap firstProjection_apply)
open DerivativeAtlasGraphParameter (gPart)
open DifferentiationCoefficientChange (coefficientChangeEquiv rowEquiv)

private def baseRetainedGraphRow {w : Bool} {D : ℕ} (a : GraphRows w D) : RetainedRows w D :=
  ⟨a.val, by
    intro h
    have h' := congrArg (fun s : SelectedRow w D => s.val.1) h
    change a.val.val.1 = 0 at h'
    exact one_ne_zero (a.property.symm.trans h')⟩

def baseVerticalGraphSlots (w : Bool) (D : ℕ) (hD : 6≤D) : GraphRows w D ↪ MonomialIndex D :=
  ⟨fun a => (nonconstantIndexEquiv D).symm ((outputComplementEquiv w D hD).symm (baseRetainedGraphRow a)),
    fun _ _ h => Subtype.ext (congrArg (fun g : RetainedRows w D => g.val)
      ((outputComplementEquiv w D hD).symm.injective ((nonconstantIndexEquiv D).symm.injective h)))⟩

theorem baseAtlas_vertical_graph_slots {D : ℕ} (hD : 6≤D) (w : Bool) (ψ : Tangent → Tangent) (F : CoefficientSpace D)
    (a : GraphRows w D) :
    baseAtlas D hD w ψ (centeredGraphRoot D) F (baseVerticalGraphSlots w D hD a) =
      graphTaylorReadout
        ((fun v => (centeredGraphRoot D ∘ baseParentParameters D) (F,v)) ∘ ψ) a := by
  let Γ := centeredGraphRoot D
  let A := coefficientsInDegree D F
  let i := (outputComplementEquiv w D hD).symm (baseRetainedGraphRow a)
  change retainedActualOutput D w ψ Γ A
      (outputComplementEquiv w D hD ((nonconstantIndexEquiv D)
        ((nonconstantIndexEquiv D).symm i))) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  unfold retainedActualOutput
  have h := actualGraphRowTaylor ψ Γ (zeroInsert (zeroIndex D) A) a
  change actualOutput D w ψ Γ (zeroInsert (zeroIndex D) A) a.val = _
  rw [h]
  congr 1
  funext v
  have hd : dropConstant D (zeroInsert (zeroIndex D) A) = A := by
    funext j
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ _ _
  change Γ (dropConstant D (zeroInsert (zeroIndex D) A),ψ v) = Γ (A,ψ v)
  rw [hd]

def liftedVerticalGraphSlots (w : Bool) (k r : ℕ) (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) :
    GraphRows w (k-r) ↪ MonomialIndex k :=
  ⟨fun a => (rowEquiv k r hr).symm
      (Sum.inl (derivativeIndex k r hrk (constantCompatibleGauge (k-r) hD w a.val))),
    fun _ _ h => Subtype.ext ((constantCompatibleGauge (k-r) hD w).injective
      ((derivativeIndex k r hrk).injective (Sum.inl.inj ((rowEquiv k r hr).symm.injective h))))⟩

theorem liftedAtlas_vertical_graph_slots {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w : Bool) (ψ : Tangent → Tangent) (F : CoefficientSpace k) (a : GraphRows w (k-r)) :
    let Γ := centeredGraphRoot (k-r)
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ)
      (Γ ∘ graphParameters k r hrk) ψ
    raw F (liftedVerticalGraphSlots w k r hr hrk hD a) =
      graphTaylorReadout ((fun v => (Γ ∘ liftedParentParameters k r hr hrk) (F,v)) ∘ ψ) a := by
  dsimp only
  let D := k-r
  let Γ := centeredGraphRoot D
  let G := gPart (coefficientChangeEquiv k r hr F)
  let Gfull := derivativeCoeffEquiv k r hrk G
  let p := constantCompatibleGauge D hD w a.val
  unfold parentAtlas
  change appendedMap (derivativeAtlas k r hrk hD w ψ Γ) _
    (coefficientChangeEquiv k r hr F) ((rowEquiv k r hr)
      ((rowEquiv k r hr).symm (Sum.inl (derivativeIndex k r hrk p)))) = _
  rw [Equiv.apply_symm_apply]
  change actualOutput D w ψ Γ Gfull
    ((constantCompatibleGauge D hD w).symm
      ((derivativeIndex k r hrk).symm (derivativeIndex k r hrk p))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact actualGraphRowTaylor ψ Γ Gfull a

end PaperI.VerticalRibbon
