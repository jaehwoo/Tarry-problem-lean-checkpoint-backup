import PaperILean.Nov17GaussVolumeOriginal
import PaperILean.OriginalWideRibbonFixedFrame

/-! Transfer the exact two fixed-anchor Gauss chart subsets back to the
original coefficients of the stopped assignment. -/

noncomputable section
namespace PaperI.GaussVolume

open Set MeasureTheory GaussScaleConversion SectionIntervalTransport FixedDRelativeStage
open scoped ENNReal

/-- The union, chart membership, exact bounds and margins for the same phases
in the original coefficient variable. Outer volume is preserved by the
fixed upper-affine coefficient change for arbitrary subsets. -/
theorem OriginalAssignedGaussVolume.original_coordinates
    {k m : ℕ} {P L W : ℝ} {q e C : ℕ}
    {bounds : StoppedGaussBoundFamily k} {B : PositiveFrame} {d : Fin 3→ℝ}
    {s : OriginalGaussWindowBounds} {T : ℝ} {schema : GaussCenterlineSchema}
    {G : GaussAssignedVolumeGeometry k m P L W q e bounds B d s T schema} {hmk : m≤k/2}
    (h : OriginalAssignedGaussVolume G hmk C) :
    ∃ Eg Ew : Set (CoefficientSpace k),
      Eg∪Ew=G.phases ∧
      (∀ F∈Eg, G.UsesChart hmk false (originalUpperCoefficientPullback F G.anchor)) ∧
      (∀ F∈Ew, G.UsesChart hmk true (originalUpperCoefficientPullback F G.anchor)) ∧
      volume Eg≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaGrid k))) ∧
      volume Ew≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaWeighted k m))) ∧
      0<gammaGrid k ∧ 0<gammaWeighted k m ∧ beta k 2≤beta k m ∧
      GaussExponentMargins.chiR k+2<beta k m ∧ (10≤k → GaussExponentMargins.chiR k+4<beta k m) := by
  obtain ⟨Eg,Ew,hCover,hChartG,hChartW,hVolG,hVolW,hMargins⟩ := h
  let f : CoefficientSpace k → CoefficientSpace k := fun F => originalUpperCoefficientPullback F G.anchor
  let original (U : Set (CoefficientSpace k)) := G.phases ∩ f ⁻¹' U
  have hImage (U : Set (CoefficientSpace k)) (hU : U⊆f '' G.phases) : f '' original U = U := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨F,hF,rfl⟩
      exact hF.2
    · intro y hy
      obtain ⟨F,hF,rfl⟩ := hU hy
      exact ⟨F,⟨hF,hy⟩,rfl⟩
  have hVolume (U : Set (CoefficientSpace k)) (hU : U⊆f '' G.phases) :
      volume (original U) = volume U := by
    calc
      _ = volume (f '' original U) := (WideRibbon.original_upper_pullback_volume G.anchor (original U)).symm
      _ = _ := congrArg volume (hImage U hU)
  have hEg : Eg⊆f '' G.phases := fun F hF => hCover ▸ Or.inl hF
  have hEw : Ew⊆f '' G.phases := fun F hF => hCover ▸ Or.inr hF
  refine ⟨original Eg,original Ew,?_,fun F hF => hChartG (f F) hF.2,
    fun F hF => hChartW (f F) hF.2,?_,?_,hMargins⟩
  · refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro F hF
    have hf : f F∈f '' G.phases := ⟨F,hF,rfl⟩
    rcases hCover.symm ▸ hf with hg|hw
    · exact Or.inl ⟨hF,hg⟩
    · exact Or.inr ⟨hF,hw⟩
  · exact (hVolume Eg hEg).trans_le hVolG
  · exact (hVolume Ew hEw).trans_le hVolW

end PaperI.GaussVolume
