import PaperILean.OriginalWideRibbonTagMeasure

noncomputable section

namespace PaperI.WideRibbon

open MeasureTheory Set OrderMIncidence
open scoped ENNReal

/-- Applying the coefficient-volume estimate after separating two charts
uses half of the original good-area threshold in each chart. The section
measure is taken before any measurable enlargement. -/
theorem two_chart_fixed_tag_volume_outer
    {ιg ιw : Type} [Fintype ιg] [Fintype ιw] {k : ℕ}
    (E : Set (CoefficientSpace k)) (G : Set (PhysicalCoordinates k))
    (a₀ : ℝ≥0∞) (ha₀ : a₀≠0) (haTop : a₀≠∞)
    (hgood : ∀ F∈E, a₀≤(volume : Measure Center) {v | (F,v)∈G})
    (Gg : ιg → Set (PhysicalCoordinates k)) (Gw : ιw → Set (PhysicalCoordinates k))
    (hcover : G⊆(⋃ i,Gg i)∪(⋃ i,Gw i))
    (Mg Mw : ℝ≥0∞) (hg : ∀ i, volume (Gg i)≤Mg) (hw : ∀ i, volume (Gw i)≤Mw) :
    let Eg := E∩{F | a₀/2≤(volume : Measure Center) {v | (F,v)∈G∩⋃ i,Gg i}}
    let Ew := E∩{F | a₀/2≤(volume : Measure Center) {v | (F,v)∈G∩⋃ i,Gw i}}
    Eg∪Ew=E ∧ volume Eg≤(Fintype.card ιg:ℝ≥0∞)*(Mg/(a₀/2)) ∧
      volume Ew≤(Fintype.card ιw:ℝ≥0∞)*(Mw/(a₀/2)) := by
  intro Eg Ew
  have hhalf : a₀/2≠0 := (ENNReal.div_pos ha₀ (by norm_num)).ne'
  have hhalfTop : a₀/2≠∞ := by
    exact (ENNReal.div_lt_top haTop (by norm_num)).ne
  refine ⟨?_,fixed_tag_coefficient_volume_outer Eg (G∩⋃ i,Gg i) _ hhalf hhalfTop
      (fun _ h => h.2) Gg inter_subset_right _ hg,
    fixed_tag_coefficient_volume_outer Ew (G∩⋃ i,Gw i) _ hhalf hhalfTop
      (fun _ h => h.2) Gw inter_subset_right _ hw⟩
  refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
  intro F hF
  let Sg : Set Center := {v | (F,v)∈G∩⋃ i,Gg i}
  let Sw : Set Center := {v | (F,v)∈G∩⋃ i,Gw i}
  by_cases hgF : a₀/2≤volume Sg
  · exact Or.inl ⟨hF,hgF⟩
  by_cases hwF : a₀/2≤volume Sw
  · exact Or.inr ⟨hF,hwF⟩
  have hsub : {v : Center | (F,v)∈G} ⊆ Sg∪Sw := by
    intro v hv
    rcases hcover hv with h | h
    · exact Or.inl ⟨hv,h⟩
    · exact Or.inr ⟨hv,h⟩
  have hle : a₀≤volume Sg+volume Sw :=
    (hgood F hF).trans ((measure_mono hsub).trans (measure_union_le _ _))
  have hlt := ENNReal.add_lt_add (lt_of_not_ge hgF) (lt_of_not_ge hwF)
  rw [ENNReal.add_halves] at hlt
  exact (not_lt_of_ge hle hlt).elim

end PaperI.WideRibbon
