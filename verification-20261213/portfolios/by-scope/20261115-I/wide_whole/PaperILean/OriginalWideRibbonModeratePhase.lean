import PaperILean.OriginalWideRibbonOriginalEndpoint

/-! The complete original moderate-ribbon input for one phase. The
side readouts are the original fixed-format inputs and are used only
to remove the finite exceptional long-coordinate parameters. -/

noncomputable section
namespace PaperI.WideRibbon
open Set Filter MeasureTheory FirstOrder BoundedCharacteristic ModerateCorridor CorridorBands
open CommonNullAssignment PaperII.EndpointRangesWhole PaperII.QuarticConnection
open scoped Topology ContDiff Matrix ENNReal
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

structure OriginalWideModeratePhase {ι : Type} [DecidableEq ι] {k : ℕ} (m : ℕ)
    (F : CoefficientSpace k) (anchor : Fin 6 → ℝ) (P w H : ℝ)
    (e ratePow comparePow fmtSize fmtDegree u pp sp : ℕ) where
  Λ : ℝ
  U : ℝ
  Cyy : ℝ
  E : Set Plane
  c : Plane → ℝ
  d : Plane → ℝ
  v : Plane → ℝ
  retain : Plane → Prop
  labels : Finset ι
  rep : ι → Plane
  fixed : ι → Fin 6 → ℝ
  index : ι
  index_mem : index∈labels
  index_frame : fixed index=anchor
  tag : ℝ × ℝ
  Q : OriginalRibbonBandResult F P Λ U Cyy (2*k) e ratePow comparePow fmtSize fmtDegree
    E c d v retain labels rep fixed .moderateRibbon tag
  width : Q.w=w
  height : Q.b-Q.a=H
  openE : IsOpen E
  smooth : ContDiffOn ℝ ∞ c E
  U_nonneg : 0≤U
  Cyy_nonneg : 0≤Cyy
  U_bound : U≤P^u
  Cyy_bound : Cyy≤P^u
  root : ∀ q∈E, originalNormalPhase F (m-1) ![c q,q.1,q.2]=0
  null : ∀ q∈E, graphZZ c q+2*d q*graphYZ c q+(d q)^2*graphYY c q=0
  pivot_lower : ∀ q∈E, (P^pp)⁻¹≤|originalNormalPhase F m ![c q,q.1,q.2]|
  pivot_upper : ∀ q∈E, |originalNormalPhase F m ![c q,q.1,q.2]|≤P^pp
  coefficient_bound : ∀ q∈E, coefficientEuclideanNorm (originalUpperCoefficientPullback F (endpointFrame c d q))≤P^pp
  curvature_upper : ∀ q∈E, |graphYY c q|+|mixedCurvature c d q|≤P^sp
  mixed_lower : ∀ q∈E, (P^sp)⁻¹≤|mixedCurvature c d q|
  σ : Type
  finite_σ : Finite σ
  L : SideGraph σ
  R : SideGraph σ
  params : σ → ℝ
  left_definable : (univ : Set ℝ).Definable Language.ring L
  right_definable : (univ : Set ℝ).Definable Language.ring R
  left_side : SideReadout L params Q.l Q.a Q.b
  right_side : SideReadout R params Q.r Q.a Q.b
  τ : ℝ
  T : ℝ
  spw : ℕ
  wpw : ℕ
  cell : CellData P τ Q.a Q.b Q.w Q.h Q.cR T spw ratePow wpw Q.l Q.r Q.core E d

def OriginalWideModeratePhase.Γ {ι : Type} [DecidableEq ι] {k m : ℕ} {F : CoefficientSpace k}
    {anchor : Fin 6 → ℝ} {P w H : ℝ} {e ratePow comparePow fmtSize fmtDegree u pp sp : ℕ}
    (X : OriginalWideModeratePhase (ι:=ι) m F anchor P w H e ratePow comparePow fmtSize fmtDegree u pp sp) :
    ℝ → ℝ := corridorMid X.Q.l X.Q.r

def OriginalWideModeratePhase.physicalPoint {ι : Type} [DecidableEq ι] {k m : ℕ}
    {F : CoefficientSpace k} {anchor : Fin 6 → ℝ} {P w H : ℝ}
    {e ratePow comparePow fmtSize fmtDegree u pp sp : ℕ}
    (X : OriginalWideModeratePhase (ι:=ι) m F anchor P w H e ratePow comparePow fmtSize fmtDegree u pp sp)
    (q : Plane) : OrderMIncidence.Center :=
  centerOfPlane (physicalFixedProjection anchor X.c X.d (ModerateCorridor.point X.Γ q))

theorem OriginalWideModeratePhase.regular_good {ι : Type} [DecidableEq ι] {k m : ℕ}
    {F : CoefficientSpace k} {anchor : Fin 6 → ℝ} {P w H : ℝ}
    {e ratePow comparePow fmtSize fmtDegree u pp sp : ℕ}
    (X : OriginalWideModeratePhase (ι:=ι) m F anchor P w H e ratePow comparePow fmtSize fmtDegree u pp sp)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions)
    (hP : 2≤P) (hw : 1≤w) (hH : 1≤H) (hWide : H≤w) :
    ∃ G : Set Plane, G⊆X.Q.certificate.prepared.goodParam ∧
      wideOriginalGoodArea P w H e≤volume (X.physicalPoint '' G) ∧
      ∀ q∈G, ContDiffAt ℝ ∞ X.Γ q.1 := by
  have hw' : 1≤X.Q.w := by rwa [X.width]
  have hH' : 1≤X.Q.b-X.Q.a := by rwa [X.height]
  have hW' : X.Q.b-X.Q.a≤X.Q.w := by rwa [X.height,X.width]
  obtain ⟨⟨hM,hA⟩,_⟩ := wide_original_certificate_geometry X.Q hP hw' hH' hW' X.index X.index_mem
  have hS : X.Q.certificate.prepared.goodParam⊆ribbonParams X.Q.a X.Q.b (X.Q.cR*X.Q.w) := by
    have h := X.Q.certificate.prepared.goodParam_subset
    rw [X.Q.certificate.actual_patch] at h
    exact h
  letI : Finite X.σ := X.finite_σ
  obtain ⟨G,_,hG,hGM,hGA,hΓ⟩ := wide_moderate_good_regularization hCell hHardt hQE hNash hPiece
    X.left_definable X.right_definable X.cell X.params X.left_side X.right_side
    X.Q.certificate.prepared.goodParam_measurable hS hM
  refine ⟨G,hG,?_,hΓ⟩
  change _≤volume ((centerOfPlane ∘ physicalFixedProjection anchor X.c X.d ∘ ModerateCorridor.point X.Γ) '' G)
  rw [Set.image_comp,Set.image_comp]
  rw [volume_centerOfPlane_image]
  change _≤volume (physicalFixedProjection anchor X.c X.d ''
    (ModerateCorridor.point (corridorMid X.Q.l X.Q.r) '' G))
  rw [(physical_fixed_area anchor X.c X.d hGM).2,hGA]
  simpa only [X.width,X.height] using hA

theorem OriginalWideModeratePhase.point {ι : Type} [DecidableEq ι] {k m : ℕ}
    {F : CoefficientSpace k} {anchor : Fin 6 → ℝ} {P w H : ℝ}
    {e ratePow comparePow fmtSize fmtDegree u nPow pp sp : ℕ}
    (X : OriginalWideModeratePhase (ι:=ι) m F anchor P w H e ratePow comparePow fmtSize fmtDegree u pp sp)
    (hm : 2≤m) (hk : m+1≤k) (hP : 2≤P) (hw : 1≤w) (hH : 1≤H) (hWide : H≤w)
    (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (q : Plane) (hq : q∈X.Q.certificate.prepared.goodParam)
    (hΓ : ContDiffAt ℝ ∞ X.Γ q.1) :
    let p := ModerateCorridor.point X.Γ q
    let g := fixedEndpointFrame anchor X.c X.d p
    let J := originalUpperCoefficientPullback F anchor
    let c := originalGaussGraphPullback anchor (fun v : Fin 2→ℝ => X.c (v 0,v 1))
    let Γ := fixedFrameRibbonSeed anchor X.Γ
    X.physicalPoint q = ![g 4,g 5] ∧
      (∀ i, originalUpperCoefficientPullback J g (OrderMSlice.rowIndex .null hm hk i)=0) ∧
      (endpointHaarPair g).2∈wideCandidateWindow P w H ratePow comparePow ∧
      WideEndpointData m (originalUpperCoefficientPullback J g) (originalGaussGraphPullback g c)
        (centeredSeed Γ g) P w H (e+max ratePow comparePow+4)
          (e+e*(2*k)+(u+max nPow (ratePow+2))) pp sp := by
  let p := ModerateCorridor.point X.Γ q
  let g := endpointFrame X.c X.d p
  let rg := fixedEndpointFrame anchor X.c X.d p
  let c := fun v : Fin 2→ℝ => X.c (v 0,v 1)
  have hP₀ : 0<P := by linarith
  have hw' : 1≤X.Q.w := by rwa [X.width]
  have hH' : 1≤X.Q.b-X.Q.a := by rwa [X.height]
  have hW' : X.Q.b-X.Q.a≤X.Q.w := by rwa [X.height,X.width]
  obtain ⟨_,hG⟩ := wide_original_certificate_geometry X.Q hP hw' hH' hW' X.index X.index_mem
  obtain ⟨hp,hR⟩ := hG q hq
  rw [X.index_frame,X.width,X.height] at hR
  have hNear : ∀ᶠ z in 𝓝 p, z∈X.E := X.openE.mem_nhds hp
  have hr : ∀ᶠ z in 𝓝 p, originalNormalPhase F (m-1) ![X.c z,z.1,z.2]=0 :=
    hNear.mono (fun u hu => X.root u hu)
  have hc : ContDiffAt ℝ ∞ X.c p := X.smooth.contDiffAt (X.openE.mem_nhds hp)
  have hκ : originalNormalPhase F m ![X.c p,p.1,p.2]≠0 :=
    abs_pos.mp ((inv_pos.mpr (pow_pos hP₀ _)).trans_le (X.pivot_lower p hp))
  have hrows := wide_physical_rows_actual_tangent hm hk F X.c X.d p (hc.of_le (by decide)) hr hκ (X.null p hp)
  have hPrep := prepared_wide_widths_from_original_ribbon_result X.Q hP hw' hH' hW'
    X.openE X.smooth X.U_nonneg X.Cyy_nonneg X.U_bound X.Cyy_bound hBudget q hq hΓ g
    (by change X.Γ q.1+q.2=q.2+X.Γ q.1; exact add_comm _ _) rfl rfl rfl
  dsimp only at hPrep
  rw [X.width,X.height] at hPrep
  have hEnd := wide_original_tangent_endpoint hm F X.c X.d p X.Γ _ _ pp sp hc hr
    (X.null p hp) (X.pivot_lower p hp) (X.pivot_upper p hp) (X.coefficient_bound p hp)
    (X.curvature_upper p hp) (X.mixed_lower p hp) hPrep
  have hF := originalUpperCoefficientPullback_relative F anchor g
  have hC := chosen_fixed_graph_pullback_relative anchor g c
  have hΓ' := chosen_fixed_seed_relative anchor g X.Γ
  have hRg : rg=originalUpperRelativeFrame anchor g := endpoint_fixed_relative _ _ _ _
  have hF₁ : originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) rg =
      originalUpperCoefficientPullback F g := by simpa only [hRg] using hF
  have hC₁ : originalGaussGraphPullback rg (originalGaussGraphPullback anchor c) =
      widePreparedGraph g X.c := by simpa only [hRg] using hC
  have hΓ₁ : centeredSeed (fixedFrameRibbonSeed anchor X.Γ) rg=centeredSeed X.Γ g := by
    simpa only [hRg] using hΓ'
  dsimp only
  change _ ∧ (∀ i, originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) rg _=0) ∧
    (endpointHaarPair rg).2∈_ ∧ WideEndpointData _ (originalUpperCoefficientPullback
      (originalUpperCoefficientPullback F anchor) rg) (originalGaussGraphPullback rg
        (originalGaussGraphPullback anchor c)) (centeredSeed (fixedFrameRibbonSeed anchor X.Γ) rg)
      _ _ _ _ _ _ _
  rw [hF₁,hC₁,hΓ₁]
  exact ⟨rfl,hrows,hR,hEnd⟩

end PaperI.WideRibbon
