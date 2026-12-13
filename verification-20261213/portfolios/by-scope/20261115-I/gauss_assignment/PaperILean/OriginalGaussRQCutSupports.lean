import PaperILean.OriginalGaussRQCutDirection

/-! Common thin-support refinement of the actual lifted cut catalogue.
Every regular lift is retained, even when several roots share one point. -/
noncomputable section
namespace PaperI
open Set FirstOrder Metric
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

structure GaussThinRootSupport {α : Type} {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables α → ℝ)} (C : CylindricalFiniteGraphCover 2 P S) where
  support : Set ((α ⊕ Fin 2) → ℝ)
  index : Fin C.count
  included : support ⊆ C.domain index
  formula : HasPolynomialSignDescription support
  direction : Option (Fin 2)
  fiber_shape : ∀ p, projectionFiber support p = ∅ ∨ GaussCutDirectionCases direction (projectionFiber support p)

theorem published_gauss_thin_root_supports {α : Type} [Finite α]
    {P : Set ((α ⊕ Fin 2) → ℝ)} {S : Set (OriginalGaussCutVariables α → ℝ)}
    (C : CylindricalFiniteGraphCover 2 P S)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hQE : PublishedRealSemialgebraicity)
    (hThin : ∀ p, interior (projectionFiber P p) = ∅)
    (hBox : ∀ p, ∃ T : ℝ, projectionFiber P p ⊆ planarCoordinateBox T) :
    ∃ J : ℕ, ∃ L : Fin J → GaussThinRootSupport C,
      ∀ p a w, w ∈ projectionFiber S (Sum.elim p a) → Sum.elim p a ∈ P →
        ∃ j, Sum.elim p a ∈ (L j).support ∧ w = C.sectionMap (L j).index (Sum.elim p a) := by
  classical
  have hd (i : Fin C.count) := published_cylindrical_timeCylinder_decomposition hCAD hQE 2
    (univ : Set (α → ℝ)) (cadUnpackedRelation 2 (C.domain i))
    (hQE.finite_sign_description _ definable_univ)
    (hQE.finite_sign_description _
      (cadUnpackedRelation_definable 2 (hasPolynomialSignDescription_definable (C.domain_sign i))))
  let D (i : Fin C.count) := Classical.choice (hd i)
  let I := (i : Fin C.count) × (D i).slicedLeaf
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hsub (i : Fin C.count) (j : (D i).slicedLeaf) (p : α → ℝ) :
      projectionFiber ((D i).slicedFiberCell j) p ⊆ projectionFiber (C.domain i) p := by
    simpa only [cadPackedRelation_unpacked] using (D i).slicedFiberCell_subset j p
  have hsub' (i : Fin C.count) (j : (D i).slicedLeaf) : (D i).slicedFiberCell j ⊆ C.domain i := by
    intro x hx
    have hx' : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      ext t
      cases t <;> rfl
    have h : (x ∘ Sum.inr) ∈ projectionFiber ((D i).slicedFiberCell j) (x ∘ Sum.inl) := by
      change Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) ∈ (D i).slicedFiberCell j
      rwa [hx']
    have H := hsub i j (x ∘ Sum.inl) h
    change Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) ∈ C.domain i at H
    rwa [hx'] at H
  have hDirection (i : Fin C.count) (j : (D i).slicedLeaf) := gauss_slicedFiber_named_direction (D i) j
  choose direction hDirection using hDirection
  let L (j : Fin (Fintype.card I)) : GaussThinRootSupport C := {
    support := (D (e j).1).slicedFiberCell (e j).2
    index := (e j).1
    included := hsub' (e j).1 (e j).2
    formula := hQE.finite_sign_description _ ((D (e j).1).slicedFiberCell_definable (e j).2)
    direction := direction (e j).1 (e j).2
    fiber_shape := by
      intro p
      let V := projectionFiber ((D (e j).1).slicedFiberCell (e j).2) p
      have hs : V ⊆ projectionFiber P p := (hsub (e j).1 (e j).2 p).trans
        (fun _ ha => C.domain_subset (e j).1 ha)
      have ht : interior V = ∅ := by
        apply Subset.antisymm _ (empty_subset _)
        rw [← hThin p]
        exact interior_mono hs
      obtain ⟨T,hT⟩ := hBox p
      have hB (i : Fin 2) (x : OriginalGaussPlane) (hx : x ∈ V) : |x i| ≤ T := hT (hs hx) i
      refine hDirection (e j).1 (e j).2 p ht ?_ ?_
      · intro i
        refine ⟨-T,?_⟩
        rintro _ ⟨a,ha,rfl⟩
        exact (abs_le.mp (hB i a ha)).1
      · intro i
        refine ⟨T,?_⟩
        rintro _ ⟨a,ha,rfl⟩
        exact (abs_le.mp (hB i a ha)).2 }
  refine ⟨_,L,?_⟩
  intro p a w hw hP
  obtain ⟨i,hi,hLift⟩ := (C.cover _ hP w).mp hw
  have hi' : a ∈ projectionFiber (cadPackedRelation 2 (cadUnpackedRelation 2 (C.domain i))) p := by
    simpa only [cadPackedRelation_unpacked] using (show a ∈ projectionFiber (C.domain i) p from hi)
  obtain ⟨j,hj⟩ := (D i).slicedFiberCell_cover (mem_univ p) hi'
  refine ⟨e.symm ⟨i,j⟩,?_,?_⟩
  · have hj' : Sum.elim p a ∈ (D i).slicedFiberCell j := hj
    have he : (L (e.symm ⟨i,j⟩)).support = (D i).slicedFiberCell j := by
      change (fun z : I => (D z.1).slicedFiberCell z.2) (e (e.symm ⟨i,j⟩)) = _
      rw [e.apply_symm_apply]
    rwa [he]
  · simpa only [L,e.apply_symm_apply] using hLift

/-- The original phase determines the planar support of every relevant cut
lift. Empty cells, points and open intervals have the same preannounced tags. -/
theorem gauss_actual_common_cut_supports {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout) (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (models : Set (CoefficientSpace k))
    (hModel : (univ : Set ℝ).Definable Language.ring models) :
    ∃ C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k (m-1)),
    let cuts := originalGaussCutSkeleton C.domain
    ∃ C₀ L A : ℝ, 1 ≤ C₀ ∧ 1 ≤ L ∧ 1 ≤ A ∧
    let R := gaussRQRadius C₀ L A
    let ρ := gaussRQDisc C₀
    ∃ D : CylindricalFiniteGraphCover 2 cuts (gaussActualRelevantCut k (m-1) cuts models),
    ∃ J : ℕ, ∃ tag : Fin J → GaussThinRootSupport D,
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ)
        (s : OriginalGaussWindowBounds) (K δ r T : ℝ),
        (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ → OriginalGaussWindowMargins s δ →
        0 < r → 5*r ≤ R s K δ →
        let p := gaussCutPhaseParams F q B s d r (R s K δ) (ρ s K δ) T
        ∀ a w, originalGaussRelevantCutLift F (m-1) (gaussOriginalInner F (m-1) q B d s models)
            (gaussOriginalOuter F (m-1) q B d s models) (projectionFiber cuts p) r a w ↔
          ∃ j, Sum.elim p a ∈ (tag j).support ∧ w = D.sectionMap (tag j).index (Sum.elim p a) := by
  obtain ⟨C⟩ := published_gauss_bounded_carrier_cover hBez hm hmk hCAD hQE
  let cuts := originalGaussCutSkeleton C.domain
  have hcut : (univ : Set ℝ).Definable Language.ring cuts := originalGaussCutSkeleton_definable _
    (fun i => hasPolynomialSignDescription_definable (C.domain_sign i))
  obtain ⟨C₀,L,A,hC₀,hL,hA,D,_,_,hex⟩ := gauss_actualRelevantCut_exact k hBez hCAD hQE m hm hmk
    cuts models hcut hModel
  obtain ⟨J,tag,hTag⟩ := published_gauss_thin_root_supports D hCAD hQE
    (gauss_cutSkeleton_thin _ C.domain_sign)
    (fun p => ⟨p (gaussCutSQ k 3),gauss_cutSkeleton_stays_in_box C p⟩)
  refine ⟨C,C₀,L,A,hC₀,hL,hA,D,J,tag,?_⟩
  intro F q B d s K δ r T hd hK hδ hKδ hg hr hrR p a w
  rw [← hex F q B d s K δ r T hd hK hδ hKδ hg hr hrR a w]
  constructor
  · intro h
    exact hTag p a w h h.1.1
  · rintro ⟨j,hj,hw⟩
    have ha := (tag j).included hj
    exact (D.cover _ (D.domain_subset _ ha) w).mpr ⟨(tag j).index,ha,hw⟩

end PaperI
