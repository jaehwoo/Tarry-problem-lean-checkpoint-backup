import PaperILean.NullSliceWideAssembly
import PaperILean.NullSliceParentFibers

/-! Identify the graph rows of the two native I2294 maps, and keep every
other output slot intact. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Set
open scoped Topology
open ParentLift StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DerivativeAtlasClosure (parentAtlas appendedMap firstProjection_apply)
open DerivativeAtlasGraphParameter (gPart)
open DifferentiationCoefficientChange (coefficientChangeEquiv rowEquiv)

private def baseRetainedGraphRow {D : ℕ} (a : GraphRows false D) : RetainedRows false D :=
  ⟨a.val, by
    intro h
    have h' := congrArg (fun s : SelectedRow false D => s.val.1) h
    change a.val.val.1 = 0 at h'
    exact one_ne_zero (a.property.symm.trans h')⟩

def baseWideGraphSlots (D : ℕ) (hD : 6≤D) : GraphRows false D ↪ MonomialIndex D :=
  ⟨fun a => (nonconstantIndexEquiv D).symm ((outputComplementEquiv false D hD).symm (baseRetainedGraphRow a)),
    fun _ _ h => Subtype.ext (congrArg (fun g : RetainedRows false D => g.val)
      ((outputComplementEquiv false D hD).symm.injective ((nonconstantIndexEquiv D).symm.injective h)))⟩

theorem baseAtlas_graph_slots {D : ℕ} (hD : 6≤D) (P : SeedPolynomial) (F : CoefficientSpace D)
    (a : GraphRows false D) :
    baseAtlas D hD false (shearCoordinates P) (centeredGraphRoot D) F (baseWideGraphSlots D hD a) =
      graphTaylorReadout
        ((fun v => (centeredGraphRoot D ∘ baseParentParameters D) (F,v)) ∘ shearCoordinates P) a := by
  let ψ := shearCoordinates P
  let Γ := centeredGraphRoot D
  let A := coefficientsInDegree D F
  let i := (outputComplementEquiv false D hD).symm (baseRetainedGraphRow a)
  change retainedActualOutput D false ψ Γ A
      (outputComplementEquiv false D hD ((nonconstantIndexEquiv D)
        ((nonconstantIndexEquiv D).symm i))) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  unfold retainedActualOutput
  have h := actualGraphRowTaylor ψ Γ (zeroInsert (zeroIndex D) A) a
  change actualOutput D false ψ Γ (zeroInsert (zeroIndex D) A) a.val = _
  rw [h]
  congr 1
  funext v
  have hd : dropConstant D (zeroInsert (zeroIndex D) A) = A := by
    funext j
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ _ _
  change Γ (dropConstant D (zeroInsert (zeroIndex D) A),ψ v) = Γ (A,ψ v)
  rw [hd]

def liftedWideGraphSlots (k r : ℕ) (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) :
    GraphRows false (k-r) ↪ MonomialIndex k :=
  ⟨fun a => (rowEquiv k r hr).symm
      (Sum.inl (derivativeIndex k r hrk (constantCompatibleGauge (k-r) hD false a.val))),
    fun _ _ h => Subtype.ext ((constantCompatibleGauge (k-r) hD false).injective
      ((derivativeIndex k r hrk).injective (Sum.inl.inj ((rowEquiv k r hr).symm.injective h))))⟩

theorem liftedAtlas_graph_slots {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (P : SeedPolynomial) (F : CoefficientSpace k) (a : GraphRows false (k-r)) :
    let ψ := shearCoordinates P
    let Γ := centeredGraphRoot (k-r)
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD false ψ Γ)
      (Γ ∘ graphParameters k r hrk) ψ
    raw F (liftedWideGraphSlots k r hr hrk hD a) =
      graphTaylorReadout ((fun v => (Γ ∘ liftedParentParameters k r hr hrk) (F,v)) ∘ ψ) a := by
  dsimp only
  let ψ := shearCoordinates P
  let D := k-r
  let Γ := centeredGraphRoot D
  let G := gPart (coefficientChangeEquiv k r hr F)
  let Gfull := derivativeCoeffEquiv k r hrk G
  let p := constantCompatibleGauge D hD false a.val
  unfold parentAtlas
  change appendedMap (derivativeAtlas k r hrk hD false ψ Γ) _
    (coefficientChangeEquiv k r hr F) ((rowEquiv k r hr)
      ((rowEquiv k r hr).symm (Sum.inl (derivativeIndex k r hrk p)))) = _
  rw [Equiv.apply_symm_apply]
  change actualOutput D false ψ Γ Gfull
    ((constantCompatibleGauge D hD false).symm
      ((derivativeIndex k r hrk).symm (derivativeIndex k r hrk p))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact actualGraphRowTaylor ψ Γ Gfull a

end PaperI.NullSlice
