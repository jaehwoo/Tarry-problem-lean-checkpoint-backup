import PaperILean.CommonNullPhaseCases
import PaperILean.CommonNullAugmentedReadout

/-! The raw algebraic graph formats depend only on the finite ranked
horizontal slots. All later cuts only restrict actual base intervals. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder Filter
open scoped Topology
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem slot_piece_horizontal_section {α : Type} {A : SideGraph α} {p : α → ℝ}
    {B : Set ℝ} {z : ℝ} (hz : z∈B) :
    {y | (y,z)∈slotPiece A p B} = scalarProjectionFiber A (Sum.elim p (fun _ => z)) := by
  ext y
  change (y∈scalarProjectionFiber A (Sum.elim p (fun _ => z)) ∧ z∈B) ↔ _
  exact and_iff_left hz

theorem actual_band_sides_readout_from_slot {α : Type} {A : SideGraph α} {p : α → ℝ}
    {Z : Set ℝ} {a b : ℝ} {l r : ℝ → ℝ}
    (hCell : slotPiece A p Z=graphCorridor a b l r)
    (hSides : ∀ z∈Ioo a b,l z<r z) (upper : Bool) :
    SideReadout (scalarEndpointRelation A upper) p (if upper then r else l) a b := by
  intro z hz x
  have hMid : ((l z+r z)/2,z)∈graphCorridor a b l r :=
    ⟨hz,⟨by linarith [hSides z hz],by linarith [hSides z hz]⟩⟩
  have hz' : z∈Z := (hCell.symm ▸ hMid : ((l z+r z)/2,z)∈slotPiece A p Z).2
  have hSection : scalarProjectionFiber A (Sum.elim p (fun _ => z))=Ioo (l z) (r z) := by
    rw [← slot_piece_horizontal_section hz']
    ext y
    change (y,z) ∈ slotPiece A p Z ↔ y ∈ Ioo (l z) (r z)
    rw [hCell]
    change (z∈Ioo a b ∧ y∈Ioo (l z) (r z)) ↔ _
    exact and_iff_right hz
  have hCl : closure (scalarProjectionFiber A (Sum.elim p (fun _ => z)))=Icc (l z) (r z) := by
    rw [hSection,closure_Ioo (hSides z hz).ne]
  cases upper <;> exact scalarEndpointRelation_realize _ _ _ hCl (hSides z hz).le

theorem actual_arc_sides_readout_from_slot {α : Type} {A : SideGraph α} {p : α → ℝ}
    {Z : Set ℝ} {a b : ℝ} {Γ : ℝ → ℝ}
    (hCell : slotPiece A p Z=graphArc a b Γ) (upper : Bool) :
    SideReadout (scalarEndpointRelation A upper) p Γ a b := by
  intro z hz x
  have hΓ : (Γ z,z)∈graphArc a b Γ := ⟨hz,rfl⟩
  have hz' : z∈Z := (hCell.symm ▸ hΓ : (Γ z,z)∈slotPiece A p Z).2
  have hSection : scalarProjectionFiber A (Sum.elim p (fun _ => z))={Γ z} := by
    rw [← slot_piece_horizontal_section hz']
    ext y
    change (y,z) ∈ slotPiece A p Z ↔ y ∈ ({Γ z} : Set ℝ)
    rw [hCell]
    change (z∈Ioo a b ∧ y=Γ z) ↔ y=Γ z
    exact and_iff_right hz
  have hCl : closure (scalarProjectionFiber A (Sum.elim p (fun _ => z)))=Icc (Γ z) (Γ z) := by
    rw [hSection,closure_singleton,Icc_self]
  cases upper <;> exact scalarEndpointRelation_realize _ _ _ hCl le_rfl

def rawSlotMidpoint {α : Type} (A : SideGraph α) : SideGraph α :=
  endpointMeanDiffGraph (scalarEndpointRelation A false) (scalarEndpointRelation A true) false

theorem rawSlotMidpoint_definable {α : Type} [Finite α] {A : SideGraph α} (hA : RD A) : RD (rawSlotMidpoint A) :=
  endpointMeanDiffGraph_definable (scalarEndpointRelation_definable hA false)
    (scalarEndpointRelation_definable hA true) false

theorem raw_slot_midpoint_readout {α : Type} {A : SideGraph α} {p : α → ℝ}
    {a b : ℝ} {l r : ℝ → ℝ}
    (hl : SideReadout (scalarEndpointRelation A false) p l a b)
    (hr : SideReadout (scalarEndpointRelation A true) p r a b) :
    SideReadout (rawSlotMidpoint A) p (corridorMid l r) a b := by
  intro z hz y
  have h := endpointMeanDiffGraph_realize (scalarEndpointRelation A false) (scalarEndpointRelation A true)
    (Sum.elim p (fun _ => z)) false (hl z hz) (hr z hz) y
  simpa only [rawSlotMidpoint,corridorMid,Bool.false_eq_true,if_false,add_comm] using h

theorem raw_slot_residual_readout {α : Type} {A : SideGraph α} {p : α → ℝ}
    {a b w : ℝ} {Γ : ℝ → ℝ} {d : (α → ℝ) → Plane → ℝ}
    (hm : SideReadout (rawSlotMidpoint A) p Γ a b) (hΓ : DifferentiableOn ℝ Γ (Ioo a b)) :
    RealizesOn (curveAsField (asScalarGraph (residualGraph (asScalarGraph (rawSlotMidpoint A)) (fieldGraph d))))
      p (transverseResidual Γ (d p) ∘ Prod.fst) (Ioo a b ×ˢ Ioo (-w) w) := by
  apply curveAsField_readout
  intro z hz y
  have hloc : ∀ᶠ t in 𝓝 z,∀ x : ℝ,
      Sum.elim p ![t,x]∈asScalarGraph (rawSlotMidpoint A) ↔ x=Γ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact hm t ht
  have h := residualGraph_realize (d:=d) (asScalarGraph (rawSlotMidpoint A)) p Γ z y
    hloc ((hΓ z hz).differentiableAt (isOpen_Ioo.mem_nhds hz))
  exact h

theorem pre_cut_scaled_slot_formats (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Fintype α] (A : SideGraph α) (hA : HasPolynomialSignDescription A) :
    ∀ n gap, RD (RankedFiberCell (scaleBoxFamily A) n gap) := by
  intro n gap
  have h := hQE.finite_sign_description _ (scaleBoxFamily_definable (hasPolynomialSignDescription_definable hA))
  exact rankedFiberCell_definable (hasPolynomialSignDescription_definable h) n gap

end

end PaperI.CommonNullAssignment
