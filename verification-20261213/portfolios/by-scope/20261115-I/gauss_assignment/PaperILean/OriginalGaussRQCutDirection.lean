import PaperILean.OriginalGaussRQBufferedInterior
import PaperILean.PlanarSlicedCellGeometry

/-! A thin CAD leaf has a fixed longitudinal direction before specialization.
Point leaves remain separate, and inactive leaves are empty. -/
noncomputable section
namespace PaperI
open Set

def GaussDirectedCutGraph (i : Fin 2) (S : Set OriginalGaussPlane) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → OriginalGaussPlane), a < b ∧ ContinuousOn γ (Ioo a b) ∧
    (∀ t ∈ Ioo a b, γ t i = t) ∧ S = γ '' Ioo a b

def GaussCutDirectionCases (i : Option (Fin 2)) (S : Set OriginalGaussPlane) : Prop :=
  i.elim (∃ z, S = {z}) (fun j => GaussDirectedCutGraph j S)

theorem gauss_planarFiber_named_direction {α : Type} {U : Set (α → ℝ)}
    (c : CylindricalLift U) (d : CylindricalLift c.region) :
    ∃ i : Option (Fin 2), ∀ {p : α → ℝ}, p ∈ U → interior (c.planarFiber d p) = ∅ →
      (∀ j : Fin 2, BddBelow ((fun x => x j) '' c.planarFiber d p)) →
      (∀ j : Fin 2, BddAbove ((fun x => x j) '' c.planarFiber d p)) →
      GaussCutDirectionCases i (c.planarFiber d p) := by
  by_cases hc : c.IsGraph
  · by_cases hd : d.IsGraph
    · refine ⟨none,?_⟩
      intro p hp _ _ _
      have he := c.planarFiber_eq_image_of_first_graph d hp hc
      have hj := d.scalarFiber_eq_singleton_of_isGraph (c.sectionMap_mem hp) hd
      exact ⟨![d.sample (c.sectionMap p),c.sample p],by rw [he,hj,image_singleton]⟩
    · refine ⟨some 0,?_⟩
      intro p hp _ hlo hhi
      have he := c.planarFiber_eq_image_of_first_graph d hp hc
      have hproj : (fun x : OriginalGaussPlane => x 0) '' c.planarFiber d p = d.scalarFiber (c.sectionMap p) := by
        rw [he,image_image]
        simp
      rcases d.bounded_scalarFiber_cases (c.sectionMap_mem hp) (hproj ▸ hlo 0) (hproj ▸ hhi 0) with
        ⟨_,hgraph,_⟩ | ⟨a,b,hab,hs⟩
      · exact (hd hgraph).elim
      · refine ⟨a,b,(fun t => ![t,c.sample p]),hab,?_,fun _ _ => rfl,by rw [he,hs]⟩
        apply continuousOn_pi.mpr
        intro j
        fin_cases j
        · exact continuousOn_id
        · exact continuousOn_const
  · refine ⟨some 1,?_⟩
    intro p hp hthin hlo hhi
    have hd := (c.isGraph_or_isGraph_of_empty_interior d hp hthin).resolve_left hc
    have hproj := c.planarFiber_coord_one_image d p
    rcases c.bounded_scalarFiber_cases hp (hproj ▸ hlo 1) (hproj ▸ hhi 1) with
      ⟨_,hgraph,_⟩ | ⟨a,b,hab,hs⟩
    · exact (hc hgraph).elim
    · refine ⟨a,b,(fun t => ![d.sample (Sum.elim p (fun _ : Unit => t)),t]),hab,?_,fun _ _ => rfl,?_⟩
      · simpa only [hs] using c.planarGraphMap_continuousOn d p
      · rw [c.planarFiber_eq_image_of_second_graph d p hd,hs]

theorem gauss_planarTower_named_direction {α : Type} {U : Set (α → ℝ)}
    {S : Set (CADVariables α 2 → ℝ)} (c : CylindricalTower U S) :
    ∃ i : Option (Fin 2), ∀ {p : α → ℝ}, p ∈ U → interior {x : OriginalGaussPlane | cadPack 2 p x ∈ S} = ∅ →
      (∀ j : Fin 2, BddBelow ((fun x => x j) '' {x : OriginalGaussPlane | cadPack 2 p x ∈ S})) →
      (∀ j : Fin 2, BddAbove ((fun x => x j) '' {x : OriginalGaussPlane | cadPack 2 p x ∈ S})) →
      GaussCutDirectionCases i {x : OriginalGaussPlane | cadPack 2 p x ∈ S} := by
  cases c with
  | step previous d _ =>
    cases previous with
    | step previous c _ =>
      cases previous
      exact gauss_planarFiber_named_direction c d

theorem gauss_slicedFiber_named_direction {α : Type} {T : Set (α → ℝ)}
    {S : Set (CADVariables α 2 → ℝ)}
    (C : CylindricalInitialBandDecomposition 2 T (cadTimeCylinder 2 S)) (j : C.slicedLeaf) :
    ∃ i : Option (Fin 2), ∀ p : α → ℝ,
      let E := projectionFiber (C.slicedFiberCell j) p
      interior E = ∅ → (∀ l : Fin 2, BddBelow ((fun x => x l) '' E)) →
      (∀ l : Fin 2, BddAbove ((fun x => x l) '' E)) → E = ∅ ∨ GaussCutDirectionCases i E := by
  obtain ⟨i,hI⟩ := gauss_planarTower_named_direction (C.tower j.val.1 j.val.2)
  refine ⟨i,?_⟩
  intro p E ht hlo hhi
  by_cases hp : p ∈ C.base j.val.1
  · right
    have hpos := C.roof_positive j.val.1 p hp
    have hv : Sum.elim p (fun _ : Unit => (C.roof j.val.1).value p / 2) ∈
        cadInitialBand (C.base j.val.1) (C.roof j.val.1).value :=
      ⟨hp,by dsimp; linarith,by dsimp; linarith⟩
    have he := C.planar_slicedFiberCell_eq_tower_fiber j hp
    dsimp only [E] at ht hlo hhi ⊢
    rw [he] at ht hlo hhi ⊢
    exact hI hv ht hlo hhi
  · exact Or.inl (C.slicedFiberCell_eq_empty_of_not_mem_base j hp)

end PaperI
