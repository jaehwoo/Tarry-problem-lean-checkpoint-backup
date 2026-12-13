import PaperILean.OriginalGaussRQFamilyLaunch
import PaperILean.OriginalGaussRQFamilyAtlasJoin

/-! The full original RQ branch has one actual buffered catalogue with
joint semialgebraic domains and eligibility, before the anchor is fixed. -/
noncomputable section
namespace PaperI
open Set FirstOrder Metric
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem published_gauss_family_common_buffered_atlas {k m : ℕ}
    (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout) (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hMono : PublishedOneVariableMonotonicity)
    (family : GaussRQModelFamily k) (hModel : (univ : Set ℝ).Definable Language.ring family) :
    ∃ C L A : ℝ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ A ∧ ∃ J : ℕ, ∃ tags : Fin J → GaussJointBufferedTag k,
      let R := gaussRQRadius C L A
      let ρ := gaussRQDisc C
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds)
        (d : Fin 3 → ℝ) (K δ r T : ℝ),
      (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ → OriginalGaussWindowMargins s δ → 0 < r → 5*r ≤ R s K δ →
      let p := gaussCutPhaseParams F q B s d r (R s K δ) (ρ s K δ) T
      let models := gaussModelsAt family p
      let inner := gaussOriginalInner F (m-1) q B d s models
      let outer := gaussOriginalOuter F (m-1) q B d s models
      ∃ chart : Fin J → OriginalGaussBufferedChart F (m-1) outer,
        (∀ i, (chart i).domain = projectionFiber (tags i).domain p ∧ (chart i).domain ⊆ planarCoordinateBox (T+r)) ∧
        ∀ a w, inner a w → a ∈ planarCoordinateBox T →
          let g := originalGaussLiftFrame (n := m-1) F a w
          let F' := originalUpperCoefficientPullback F g
          let x := Sum.elim p (Sum.elim (Sum.elim F' g) (Sum.elim a w))
          (∀ j, x ∈ (tags j).eligible → (chart j).Eligible a w (r/4)) ∧ ∃ j, x ∈ (tags j).eligible := by
  classical
  obtain ⟨C⟩ := published_gauss_bounded_carrier_cover hBez hm hmk hCAD hQE
  let cuts := originalGaussCutSkeleton C.domain
  have hCut := originalGaussCutSkeleton_definable C.domain
    (fun i => hasPolynomialSignDescription_definable (C.domain_sign i))
  obtain ⟨C₀,L,A,hC₀,hL,hA,D,_,hPos,hLaunch,hExact⟩ :=
    gauss_familyRelevantCut_with_shared_launch k hBez hCAD hQE m hm hmk cuts family hCut hModel
  let R := gaussRQRadius C₀ L A
  let ρ := gaussRQDisc C₀
  obtain ⟨M,Lift,hLift⟩ := published_gauss_thin_root_supports D hCAD hQE
    (gauss_cutSkeleton_thin _ C.domain_sign)
    (fun p => ⟨p (gaussCutSQ k 3),gauss_cutSkeleton_stays_in_box C p⟩)
  obtain ⟨N,monotone,hMonotone⟩ := published_gauss_join_monotone_lift_tags D Lift hCAD hCell hHardt hQE hMono hLift
  have hCov (p : GaussCutPhaseParam k → ℝ) (a w : OriginalGaussPlane)
      (h : w ∈ projectionFiber (gaussFamilyRelevantCut k (m-1) cuts family) (Sum.elim p a)) :
      ∃ i, Sum.elim (Sum.elim p a) w ∈ (monotone i).graph := hMonotone p a w h h.1.1
  obtain ⟨tags,hTags⟩ := gauss_family_buffered_atlas_of_exact_cut_catalogue family hModel C D monotone hCov
  let I := Fin C.count ⊕ Fin N
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨C₀,L,A,hC₀,hL,hA,_,tags ∘ e,?_⟩
  intro R' ρ' F q B s d K δ r T hd hK hδ hKδ hgap hr hrR p models inner outer
  have hρ : 0 ≤ ρ s K δ := (hPos s K δ hgap.launchNorm hK hδ).2.le
  obtain ⟨chart,hD,hEligible⟩ := hTags F q B s d r (R s K δ) (ρ s K δ) T hd hr hrR hρ
    (hExact F q B d s K δ r T hd hK hδ hKδ hgap hr hrR)
  refine ⟨chart ∘ e,fun i => hD (e i),?_⟩
  intro a w hInner hBox g F' x
  obtain ⟨b,hb,hDisc⟩ := hLaunch F q B d s K δ r T a w hd hK hδ hKδ hgap hInner
  obtain ⟨hAll,i,hi⟩ := hEligible a w hInner hBox b hb hDisc
  refine ⟨fun j hj => hAll (e j) hj,e.symm i,?_⟩
  change x ∈ (tags (e (e.symm i))).eligible
  rwa [e.apply_symm_apply]

end PaperI
