import PaperILean.CommonNullBandReadout
import PaperILean.CommonNullRoutes
import PaperILean.CommonNullCellGeometry
import PaperILean.CommonNullCollarSeed
import PaperILean.PublishedSemialgebraicSelection

/-! Joint readouts of the actual band side, width and residual. The source
domain and its empty fibers are preserved. Routing uses the displayed
strict and weak cutoffs, including at exact dyadic endpoints. -/

noncomputable section

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory FirstOrder
open scoped Topology
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev RD {α : Type} (G : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private theorem measurable_unique_scalar (hQE : PublishedRealSemialgebraicity)
    (hHardt : PublishedSemialgebraicHardtTriviality) {α : Type} [Finite α]
    {G : Set ((α ⊕ Unit) → ℝ)} (hG : RD G) : Measurable (uniqueGraphValue G) := by
  let Q := uniqueGraphRelation G
  let D := uniqueGraphDomain G
  have hQ : RD Q := uniqueGraphRelation_definable hG
  have hD : MeasurableSet D := by
    simpa only [← BorelSpace.measurable_eq] using
      hasPolynomialSignDescription_borel (hQE.finite_sign_description D (uniqueGraphDomain_definable hG))
  obtain ⟨s,hs,hsQ⟩ := published_semialgebraic_borel_selection hQE hHardt Q
    (hQE.finite_sign_description Q hQ)
  let f : D → ℝ := fun x => s x ()
  have hf : Measurable f := (measurable_pi_apply ()).comp hs
  let p := Function.extend Subtype.val f (fun _ : α → ℝ => 0)
  have hp : Measurable p := (MeasurableEmbedding.subtype_coe hD).measurable_extend hf measurable_const
  convert hp using 1
  funext x
  by_cases hx : x ∈ D
  · have hv := hsQ (⟨x,hx⟩ : D)
    have h := (uniqueGraphValue_eq G x (f ⟨x,hx⟩) hv).2
    exact h.trans ((Subtype.val_injective.extend_apply _ _ ⟨x,hx⟩).symm)
  · rw [uniqueGraphValue, dif_neg hx]
    have hX : x ∉ Set.range (Subtype.val : D → (α → ℝ)) := by
      rintro ⟨y,hy⟩
      exact hx (hy ▸ y.property)
    exact (Function.extend_apply' f (fun _ => (0 : ℝ)) x hX).symm

private def sideCoordinates {α : Type} (x : (α → ℝ) × ℝ) : (α ⊕ Unit) → ℝ :=
  Sum.elim x.1 (fun _ => x.2)

private theorem measurable_sideCoordinates {α : Type} [Finite α] :
    Measurable (sideCoordinates : (α → ℝ) × ℝ → (α ⊕ Unit) → ℝ) := by
  apply measurable_pi_lambda
  rintro (i | i)
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact measurable_snd

private def midpointRelation {α : Type} (G : ModerateCorridor.SideGraph α) :
    Set ((α ⊕ Fin 2) → ℝ) :=
  asScalarGraph (endpointMeanDiffGraph (scalarEndpointRelation G false)
    (scalarEndpointRelation G true) false)

private def widthRelation {α : Type} (G : ModerateCorridor.SideGraph α) :
    Set (((α ⊕ Unit) ⊕ Unit) → ℝ) :=
  endpointMeanDiffGraph (scalarEndpointRelation G false) (scalarEndpointRelation G true) true

private theorem band_midpoint_readout {α : Type} {G : ModerateCorridor.SideGraph α} {p : α → ℝ}
    {a b : ℝ} {l r : ℝ → ℝ}
    (hL : SideReadout (scalarEndpointRelation G false) p l a b)
    (hR : SideReadout (scalarEndpointRelation G true) p r a b) {z : ℝ} (hz : z ∈ Ioo a b) (v : ℝ) :
    Sum.elim p ![z,v] ∈ midpointRelation G ↔ v = corridorMid l r z := by
  change Sum.elim (Sum.elim p (fun _ => z)) (fun _ => v) ∈
    endpointMeanDiffGraph (scalarEndpointRelation G false) (scalarEndpointRelation G true) false ↔ _
  simpa [corridorMid,add_comm] using
    endpointMeanDiffGraph_realize _ _ (Sum.elim p (fun _ : Unit => z)) false (hL z hz) (hR z hz) v

private theorem band_width_readout {α : Type} (G : ModerateCorridor.SideGraph α) {p : α → ℝ}
    {a b : ℝ} {l r : ℝ → ℝ}
    (hL : SideReadout (scalarEndpointRelation G false) p l a b)
    (hR : SideReadout (scalarEndpointRelation G true) p r a b) {z : ℝ} (hz : z ∈ Ioo a b) :
    uniqueGraphValue (widthRelation G) (sideCoordinates (p,z)) = corridorWidth l r z := by
  apply (uniqueGraphValue_eq _ _ _ (fun v => ?_)).2
  have hv : v = fun _ => v () := by funext i; cases i; rfl
  conv_lhs => rw [hv]
  simpa [widthRelation, sideCoordinates, corridorWidth, sub_eq_add_neg] using
    endpointMeanDiffGraph_realize _ _ (Sum.elim p (fun _ : Unit => z)) true (hL z hz) (hR z hz) (v ())

private theorem band_residual_readout {α : Type} {G : ModerateCorridor.SideGraph α} {p : α → ℝ}
    {d : (α → ℝ) → Plane → ℝ} {a b : ℝ} {l r : ℝ → ℝ}
    (hL : SideReadout (scalarEndpointRelation G false) p l a b)
    (hR : SideReadout (scalarEndpointRelation G true) p r a b) {z : ℝ} (hz : z ∈ Ioo a b)
    (hl : DifferentiableAt ℝ l z) (hr : DifferentiableAt ℝ r z) :
    uniqueGraphValue (residualGraph (midpointRelation G) (fieldGraph d)) (sideCoordinates (p,z)) =
      corridorResidual (d p) l r z := by
  apply (uniqueGraphValue_eq _ _ _ (fun v => ?_)).2
  have hv : v = fun _ => v () := by funext i; cases i; rfl
  conv_lhs => rw [hv]
  have hnear : ∀ᶠ t in 𝓝 z, ∀ x : ℝ, Sum.elim p ![t,x] ∈ midpointRelation G ↔
      x = corridorMid l r t := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht x using band_midpoint_readout hL hR ht x
  exact residualGraph_realize _ p (corridorMid l r) z (v ()) hnear
    ((hl.add hr).div_const 2)

theorem canonical_actual_band_width_residual
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {α : Type} [Fintype α] {G : ModerateCorridor.SideGraph α} (hG : RD G)
    {d : (α → ℝ) → Plane → ℝ} (hd : RD (fieldGraph d)) :
    ∃ w f : (α → ℝ) × ℝ → ℝ, Measurable w ∧ Measurable f ∧
      (∀ p a b (l r : ℝ → ℝ), planeFiber G p = graphCorridor a b l r →
        (∀ z ∈ Ioo a b, l z < r z) → DifferentiableOn ℝ l (Ioo a b) →
        DifferentiableOn ℝ r (Ioo a b) → ∀ z ∈ Ioo a b,
          w (p,z) = corridorWidth l r z ∧ f (p,z) = corridorResidual (d p) l r z) ∧
      (∀ p a b (Γ : ℝ → ℝ), planeFiber G p = graphArc a b Γ →
        DifferentiableOn ℝ Γ (Ioo a b) → ∀ z ∈ Ioo a b,
          w (p,z) = 0 ∧ f (p,z) = transverseResidual Γ (d p) z) := by
  have hL := scalarEndpointRelation_definable hG false
  have hR := scalarEndpointRelation_definable hG true
  have hW : RD (widthRelation G) := endpointMeanDiffGraph_definable hL hR true
  have hM : RD (midpointRelation G) := asScalarGraph_definable (endpointMeanDiffGraph_definable hL hR false)
  have hA := residualGraph_definable hM hd
  refine ⟨uniqueGraphValue (widthRelation G) ∘ sideCoordinates,
    uniqueGraphValue (residualGraph (midpointRelation G) (fieldGraph d)) ∘ sideCoordinates,
    (measurable_unique_scalar hQE hHardt hW).comp measurable_sideCoordinates,
    (measurable_unique_scalar hQE hHardt hA).comp measurable_sideCoordinates,?_,?_⟩
  · intro p a b l r hg hlr hl hr z hz
    have hL := actual_corridor_side_readout hg hlr false
    have hR := actual_corridor_side_readout hg hlr true
    exact ⟨band_width_readout _ hL hR hz,band_residual_readout hL hR hz
      ((hl z hz).differentiableAt (isOpen_Ioo.mem_nhds hz))
      ((hr z hz).differentiableAt (isOpen_Ioo.mem_nhds hz))⟩
  · intro p a b Γ hg hΓ z hz
    have hL := actual_graph_arc_side_readout hg false
    have hR := actual_graph_arc_side_readout hg true
    have hf := (hΓ z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)
    have hMid : corridorMid Γ Γ = Γ := funext fun t => by unfold corridorMid; ring
    refine ⟨(band_width_readout _ hL hR hz).trans (by simp [corridorWidth]),?_⟩
    simpa [corridorResidual,transverseResidual,hMid] using band_residual_readout hL hR hz hf hf

end PaperI.CommonNullAssignment
