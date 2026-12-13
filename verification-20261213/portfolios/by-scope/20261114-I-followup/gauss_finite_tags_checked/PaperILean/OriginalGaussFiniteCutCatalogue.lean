import PaperILean.OriginalGaussCutTagFormat
import PaperILean.OriginalGaussCutCells
import PaperILean.OriginalGaussCutCatalogueFormat

/-! For one declared lifted cut catalogue, retain the branch in each
collar and cover every near-cut original lift on that same branch. -/
noncomputable section
namespace PaperI
open Set Metric

structure OriginalGaussCutGraphTag {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (cuts : Set OriginalGaussPlane)
    (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop) (r : ℝ) where
  interval : Set ℝ
  interval_ordConnected : OrdConnected interval
  direction : Fin 2
  center : ℝ → OriginalGaussPlane
  root : ℝ → OriginalGaussPlane
  direction_identity : ∀ t ∈ interval, center t direction = t
  center_continuous : ContinuousOn center interval
  center_monotone : ∀ j, MonotoneOn (fun t => center t j) interval ∨
    AntitoneOn (fun t => center t j) interval
  root_continuous : ContinuousOn root interval
  relevant : ∀ t ∈ interval, originalGaussRelevantCutLift F n inner outer cuts r (center t) (root t)
  collar_bounded : Bornology.IsBounded ((WithLp.equiv 2 (Fin 2→ℝ)).symm ''
    originalGaussCutCollar interval center r)

theorem originalGauss_cut_tags_cover_near_actual_lifts {k : ℕ}
    (F : CoefficientSpace k) (n : ℕ)
    (cuts : Set OriginalGaussPlane) (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (r : ℝ) (hr : 0 < r) {J : Type*}
    (tags : J → OriginalGaussCutGraphTag F n cuts inner outer r)
    (hcover : ∀ s v, originalGaussRelevantCutLift F n inner outer cuts r s v →
      ∃ j, ∃ t ∈ (tags j).interval, (tags j).center t = s ∧ (tags j).root t = v) :
    ∃ C : J → OriginalGaussBufferedChart F n outer,
      (∀ j, (C j).domain = originalGaussCutCollar (tags j).interval (tags j).center r) ∧
      ∀ a w, inner a w → (∃ s ∈ cuts, dist a s ≤ r/4) →
        ∀ b, OriginalGaussRetainedBall F n outer a w (5*r) b →
          ∃ j, (C j).Eligible a w (r/4) := by
  classical
  have hAt j :=
    originalGauss_cut_chart_eligibility F n outer (tags j).interval_ordConnected (tags j).direction
      (tags j).center (tags j).root (tags j).direction_identity (tags j).center_continuous
      (tags j).center_monotone (tags j).root_continuous r hr (tags j).collar_bounded
      (fun t ht => originalGauss_relevant_cut_has_retained_ball F n inner outer cuts r hr _ _
        ((tags j).relevant t ht))
  choose C hC hNear using hAt
  refine ⟨C,hC,?_⟩
  rintro a w ha ⟨s,hs,hnear⟩ b hb
  have ht := originalGauss_inner_root_near_cut_retains_lift F n inner outer cuts r a w s
    ha hs hnear b hb
  obtain ⟨j,t,ht,hc,hroot⟩ := hcover s (b s) ht
  refine ⟨j,hNear j t ht a w (hc.symm ▸ hnear) b hb ?_⟩
  rw [hc,hroot]

theorem originalGauss_monotone_catalogue_tag_from_cell {k : ℕ}
    (F : CoefficientSpace k) (n : ℕ) (cuts C : Set OriginalGaussPlane)
    (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (r : ℝ) (hcell : IsPlanarCylindricalCell C) (hthin : interior C = ∅)
    (lift : OriginalGaussPlane → OriginalGaussPlane)
    (hc : ContinuousOn lift C)
    (hRel : ∀ a ∈ C, originalGaussRelevantCutLift F n inner outer cuts r a (lift a)) :
    ∃ (i : Fin 2) (I : Set ℝ) (center root : ℝ → OriginalGaussPlane),
      OrdConnected I ∧ ContinuousOn center I ∧ ContinuousOn root I ∧
      (∀ t ∈ I, center t i = t) ∧ C = center '' I ∧
      (∀ t ∈ I, root t = lift (center t) ∧
        originalGaussRelevantCutLift F n inner outer cuts r (center t) (root t)) := by
  obtain ⟨i,I,center,hI,hC,hCoord,hCover⟩ := originalGauss_cut_cell_graph hcell hthin
  have hm : MapsTo center I C := by
    rw [hCover]
    exact mapsTo_image center I
  exact ⟨i,I,center,lift ∘ center,hI,hC,hc.comp hC hm,hCoord,hCover,
    fun t ht => ⟨rfl,hRel _ (hm ht)⟩⟩

end PaperI
