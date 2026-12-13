import PaperILean.CommonNullActiveCases
import PaperILean.CommonNullSlotGraphs

/-! The underlying finite ranked slot gives the actual graph data for
the original band, without depending on any of the quantitative cuts. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder Filter
open scoped Topology
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

theorem original_band_slot_sides {α : Type} {A : SideGraph α}
    {B : CertificateBandTemplate (α ⊕ Unit)} {V : ℕ} (P : BandedSlotProvenance (scaleBoxFamily A) B V)
    {T : ℝ} (j : Fin B.count) (p : α → ℝ) {a b : ℝ} {l r : ℝ → ℝ}
    (h : CorridorBands.planeFiber (actualBandFamily B T j) p=graphCorridor a b l r)
    (hs : ∀ z∈Ioo a b,l z<r z) :
    let S := RankedFiberCell (scaleBoxFamily A) (P.slot j).1.val (P.slot j).2
    let q := Sum.elim p (fun _ : Unit => T)
    SideReadout (scalarEndpointRelation S false) q l a b ∧
    SideReadout (scalarEndpointRelation S true) q r a b ∧
    SideReadout (rawSlotMidpoint S) q (corridorMid l r) a b := by
  intro S q
  have he : slotPiece S q (P.base j q)=graphCorridor a b l r := by
    rw [actualBandFamily_fiber,P.exact_slot] at h
    exact h
  have hl := actual_band_sides_readout_from_slot he hs false
  have hr := actual_band_sides_readout_from_slot he hs true
  exact ⟨hl,hr,raw_slot_midpoint_readout hl hr⟩

theorem original_arc_slot_midpoint {α : Type} {A : SideGraph α}
    {B : CertificateBandTemplate (α ⊕ Unit)} {V : ℕ} (P : BandedSlotProvenance (scaleBoxFamily A) B V)
    {T : ℝ} (j : Fin B.count) (p : α → ℝ) {a b : ℝ} {Γ : ℝ → ℝ}
    (h : CorridorBands.planeFiber (actualBandFamily B T j) p=graphArc a b Γ) :
    let S := RankedFiberCell (scaleBoxFamily A) (P.slot j).1.val (P.slot j).2
    let q := Sum.elim p (fun _ : Unit => T)
    SideReadout (rawSlotMidpoint S) q Γ a b := by
  intro S q
  have he : slotPiece S q (P.base j q)=graphArc a b Γ := by
    rw [actualBandFamily_fiber,P.exact_slot] at h
    exact h
  have hl := actual_arc_sides_readout_from_slot he false
  have hr := actual_arc_sides_readout_from_slot he true
  have hMid : corridorMid Γ Γ=Γ := by
    funext z
    simp [corridorMid]
  rw [← hMid]
  exact raw_slot_midpoint_readout hl hr

theorem original_slot_residual_curve {α : Type} {S : SideGraph α} {p : α → ℝ}
    {a b : ℝ} {Γ : ℝ → ℝ} {d : (α → ℝ) → Plane → ℝ}
    (hM : SideReadout (rawSlotMidpoint S) p Γ a b)
    (hΓ : DifferentiableOn ℝ Γ (Ioo a b)) :
    ∀ z∈Ioo a b,∀ x,
      Sum.elim p ![z,x]∈asScalarGraph (residualGraph (asScalarGraph (rawSlotMidpoint S)) (CorridorBands.fieldGraph d)) ↔
        x=transverseResidual Γ (d p) z := by
  intro z hz x
  have hloc : ∀ᶠ t in 𝓝 z,∀ y : ℝ,
      Sum.elim p ![t,y]∈asScalarGraph (rawSlotMidpoint S) ↔ y=Γ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact hM t ht
  exact residualGraph_realize (d:=d) (asScalarGraph (rawSlotMidpoint S)) p Γ z x
    hloc ((hΓ z hz).differentiableAt (isOpen_Ioo.mem_nhds hz))

end

end PaperI.CommonNullAssignment
