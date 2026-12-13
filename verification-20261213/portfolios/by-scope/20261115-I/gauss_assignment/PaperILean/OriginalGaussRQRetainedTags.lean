import PaperILean.OriginalGaussRQMonotoneTags
import PaperILean.OriginalGaussFiniteCutCatalogue

/-! Keep every monotone tag attached to the original single-valued lifted
CAD section, including point cells and interior critical event points. -/
noncomputable section
namespace PaperI
open Set FirstOrder Metric
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

structure GaussMonotoneLiftTag {α : Type} {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables α → ℝ)} (C : CylindricalFiniteGraphCover 2 P S) where
  graph : Set (OriginalGaussCutVariables α → ℝ)
  graph_def : (univ : Set ℝ).Definable Language.ring graph
  parent : Fin C.count
  graph_in_parent : graph ⊆ selectedFunctionGraph (C.domain parent) (C.sectionMap parent)
  direction : Fin 2
  monotone_support : ∀ p : α → ℝ, ∃ (I : Set ℝ) (center : ℝ → OriginalGaussPlane),
    OrdConnected I ∧ ContinuousOn center I ∧ (∀ t ∈ I, center t direction = t) ∧
    (∀ i, MonotoneOn (fun t => center t i) I ∨ AntitoneOn (fun t => center t i) I) ∧
    projectionFiber (projectionDomain graph) p = center '' I

theorem published_gauss_retain_monotone_lift_tags {α : Type} [Finite α]
    {P : Set ((α ⊕ Fin 2) → ℝ)} {S : Set (OriginalGaussCutVariables α → ℝ)}
    (C : CylindricalFiniteGraphCover 2 P S) (L : GaussThinRootSupport C)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hMono : PublishedOneVariableMonotonicity) :
    ∃ J : ℕ, ∃ tag : Fin J → GaussMonotoneLiftTag C,
      ∀ x, x ∈ selectedFunctionGraph L.support (C.sectionMap L.index) ↔ ∃ j, x ∈ (tag j).graph := by
  let G := selectedFunctionGraph L.support (C.sectionMap L.index)
  have hG := hasPolynomialSignDescription_definable
    (selectedFunctionGraph_restrict L.included _ L.formula (C.graph_sign L.index))
  have hsub : G ⊆ selectedFunctionGraph (C.domain L.index) (C.sectionMap L.index) :=
    fun _ h => ⟨L.included h.1,h.2⟩
  have hproj (p : α → ℝ) (a w : OriginalGaussPlane) (h : Sum.elim (Sum.elim p a) w ∈ G) :
      Sum.elim p a ∈ L.support := h.1
  have hLift (p : α → ℝ) (a : OriginalGaussPlane) (h : Sum.elim p a ∈ L.support) :
      ∃ w, Sum.elim (Sum.elim p a) w ∈ G := ⟨C.sectionMap L.index (Sum.elim p a),h,rfl⟩
  cases hdir : L.direction with
  | none =>
    have hshape (p : α → ℝ) := L.fiber_shape p
    simp only [hdir,GaussCutDirectionCases,Option.elim_none] at hshape
    let tag : GaussMonotoneLiftTag C := ⟨G,hG,L.index,hsub,0,by
      intro p
      have hE : projectionFiber (projectionDomain G) p = projectionFiber L.support p := by
        ext a
        exact ⟨fun ⟨w,h⟩ => hproj p a w h,fun h => hLift p a h⟩
      rw [hE]
      rcases hshape p with hn | ⟨a,ha⟩
      · rw [hn]
        exact ⟨∅,fun _ => 0,inferInstance,continuousOn_empty _,by simp,
          fun _ => Or.inl (by simp [MonotoneOn]),by simp⟩
      · rw [ha]
        refine ⟨{a 0},fun _ => a,inferInstance,continuousOn_const,?_,fun _ => Or.inl (by simp [MonotoneOn]),?_⟩
        · intro t ht
          exact (mem_singleton_iff.mp ht).symm
        · simp only [image_singleton]⟩
    exact ⟨1,fun _ => tag,fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩
  | some d =>
    have hshape (p : α → ℝ) := L.fiber_shape p
    simp only [hdir,GaussCutDirectionCases,Option.elim_some] at hshape
    obtain ⟨J,graphs,hF,hCov,hArc⟩ := published_gauss_directed_monotone_tags L.support G d
      hCAD hCell hHardt hQE hMono (hasPolynomialSignDescription_definable L.formula) hG hproj hLift hshape
    let tag (j : Fin J) : GaussMonotoneLiftTag C := ⟨graphs j,hF j,L.index,
      fun x hx => hsub ((hCov x).mpr ⟨j,hx⟩),d,by
        intro p
        obtain ⟨I,center,hI,hC,hCoord,hMon,hImg⟩ := hArc j p
        exact ⟨I,center,hI,hC,hCoord,hMon,Set.ext hImg⟩⟩
    exact ⟨J,tag,hCov⟩

theorem published_gauss_join_monotone_lift_tags {α : Type} [Finite α]
    {P : Set ((α ⊕ Fin 2) → ℝ)} {S : Set (OriginalGaussCutVariables α → ℝ)}
    (C : CylindricalFiniteGraphCover 2 P S) {J : ℕ} (L : Fin J → GaussThinRootSupport C)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hMono : PublishedOneVariableMonotonicity)
    (hCover : ∀ p a w, w ∈ projectionFiber S (Sum.elim p a) → Sum.elim p a ∈ P →
        ∃ j, Sum.elim p a ∈ (L j).support ∧ w = C.sectionMap (L j).index (Sum.elim p a)) :
    ∃ M : ℕ, ∃ tags : Fin M → GaussMonotoneLiftTag C,
      ∀ p a w, w ∈ projectionFiber S (Sum.elim p a) → Sum.elim p a ∈ P →
        ∃ j, Sum.elim (Sum.elim p a) w ∈ (tags j).graph := by
  classical
  have h j := published_gauss_retain_monotone_lift_tags C (L j) hCAD hCell hHardt hQE hMono
  choose N tag hTag using h
  let T := (i : Fin J) × Fin (N i)
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let tags (i : Fin (Fintype.card T)) := tag (e i).1 (e i).2
  refine ⟨_,tags,?_⟩
  intro p a w hw hp
  obtain ⟨j,hj,he⟩ := hCover p a w hw hp
  obtain ⟨l,hl⟩ := (hTag j (Sum.elim (Sum.elim p a) w)).mp ⟨hj,he.symm⟩
  refine ⟨e.symm ⟨j,l⟩,?_⟩
  change Sum.elim (Sum.elim p a) w ∈ ((fun z : T => tag z.1 z.2) (e (e.symm ⟨j,l⟩))).graph
  rwa [e.apply_symm_apply]

end PaperI
