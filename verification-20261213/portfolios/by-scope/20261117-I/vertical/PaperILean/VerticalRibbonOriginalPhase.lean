import PaperILean.VerticalRibbonPhysicalEndpoint
import PaperILean.OriginalWideRibbonModeratePhase

noncomputable section
namespace PaperI.VerticalRibbon

open Set Filter MeasureTheory FirstOrder
open CommonNullAssignment WideRibbon ModerateCorridor CorridorBands
open PaperII.EndpointRangesWhole PaperII.QuarticConnection
open scoped Topology ContDiff Matrix ENNReal
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

structure OriginalVerticalRibbonPhase {ι : Type} [DecidableEq ι] {k : ℕ} (m : ℕ)
    (F : CoefficientSpace k) (anchor : Fin 6 → ℝ) (P W L : ℝ)
    (e ratePow comparePow fmtSize fmtDegree u pp sp seedPow : ℕ) where
  Λ : ℝ
  U : ℝ
  Cyy : ℝ
  E : Set WideRibbon.Plane
  c : WideRibbon.Plane → ℝ
  d : WideRibbon.Plane → ℝ
  v : WideRibbon.Plane → ℝ
  retain : WideRibbon.Plane → Prop
  labels : Finset ι
  rep : ι → WideRibbon.Plane
  fixed : ι → Fin 6 → ℝ
  index : ι
  index_mem : index∈labels
  index_frame : fixed index=anchor
  tag : ℝ × ℝ
  route : CertificateRoute
  Q : OriginalRibbonBandResult F P Λ U Cyy (2*k) e ratePow comparePow fmtSize fmtDegree
    E c d v retain labels rep fixed route tag
  width : Q.certificate.prepared.transverse=W
  height : Q.b-Q.a=L
  seedFirst : ∀ q∈Q.certificate.prepared.goodParam,
    |deriv (corridorMid Q.l Q.r) q.1-d (ModerateCorridor.point (corridorMid Q.l Q.r) q)|≤P^seedPow*L
  seedHigher : ∀ q∈Q.certificate.prepared.goodParam, ∀ j : ℕ, 2≤j → j≤2*(k-m+2) →
    |iteratedDeriv j (corridorMid Q.l Q.r) q.1|≤P^seedPow*L^(3-(j:ℤ))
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

def OriginalVerticalRibbonPhase.Γ {ι : Type} [DecidableEq ι] {k m : ℕ} {F : CoefficientSpace k}
    {anchor : Fin 6 → ℝ} {P W L : ℝ} {e ratePow comparePow fmtSize fmtDegree u pp sp seedPow : ℕ}
    (X : OriginalVerticalRibbonPhase (ι:=ι) m F anchor P W L e ratePow comparePow fmtSize fmtDegree u pp sp seedPow) :
    ℝ → ℝ := corridorMid X.Q.l X.Q.r

def OriginalVerticalRibbonPhase.physicalPoint {ι : Type} [DecidableEq ι] {k m : ℕ}
    {F : CoefficientSpace k} {anchor : Fin 6 → ℝ} {P W L : ℝ}
    {e ratePow comparePow fmtSize fmtDegree u pp sp seedPow : ℕ}
    (X : OriginalVerticalRibbonPhase (ι:=ι) m F anchor P W L e ratePow comparePow fmtSize fmtDegree u pp sp seedPow)
    (q : WideRibbon.Plane) : OrderMIncidence.Center :=
  centerOfPlane (physicalFixedProjection anchor X.c X.d (ModerateCorridor.point X.Γ q))

theorem OriginalVerticalRibbonPhase.regular_good {ι : Type} [DecidableEq ι] {k m : ℕ}
    {F : CoefficientSpace k} {anchor : Fin 6 → ℝ} {P W L : ℝ}
    {e ratePow comparePow fmtSize fmtDegree u pp sp seedPow : ℕ}
    (X : OriginalVerticalRibbonPhase (ι:=ι) m F anchor P W L e ratePow comparePow fmtSize fmtDegree u pp sp seedPow)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions)
    (hP : 2≤P) (hW : 1≤W) (hL : 1≤L) (hVertical : W≤L) :
    ∃ G : Set WideRibbon.Plane, G⊆X.Q.certificate.prepared.goodParam ∧
      verticalGoodArea L W≤volume (X.physicalPoint '' G) ∧
      ∀ q∈G, ContDiffAt ℝ ∞ X.Γ q.1 := by
  have hL' : 1≤X.Q.b-X.Q.a := by rwa [X.height]
  have hW' : 1≤X.Q.certificate.prepared.transverse := by rwa [X.width]
  have hWL : X.Q.certificate.prepared.transverse≤X.Q.b-X.Q.a :=
    X.width.trans_le (hVertical.trans_eq X.height.symm)
  obtain ⟨_,⟨hM,hA⟩,_⟩ := vertical_certificate_geometry X.Q hP hL' hW' hWL X.index X.index_mem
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

theorem OriginalVerticalRibbonPhase.point {ι : Type} [DecidableEq ι] {k m : ℕ}
    {F : CoefficientSpace k} {anchor : Fin 6 → ℝ} {P W L : ℝ}
    {e ratePow comparePow fmtSize fmtDegree u nPow pp sp seedPow : ℕ}
    (X : OriginalVerticalRibbonPhase (ι:=ι) m F anchor P W L e ratePow comparePow fmtSize fmtDegree u pp sp seedPow)
    (hm : 2≤m) (hk : m+1≤k) (hmK : m≤k/2) (hP : 2≤P) (hW : 1≤W) (hL : 1≤L) (hVertical : W≤L)
    (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (q : WideRibbon.Plane) (hq : q∈X.Q.certificate.prepared.goodParam)
    (hΓ : ContDiffAt ℝ ∞ X.Γ q.1) :
    let p := ModerateCorridor.point X.Γ q
    let g := fixedEndpointFrame anchor X.c X.d p
    let J := originalUpperCoefficientPullback F anchor
    let c := originalGaussGraphPullback anchor (fun v : Fin 2→ℝ => X.c (v 0,v 1))
    let Γ := fixedFrameRibbonSeed anchor X.Γ
    X.physicalPoint q = ![g 4,g 5] ∧
      (∀ i, originalUpperCoefficientPullback J g (OrderMSlice.rowIndex .null hm hk i)=0) ∧
      (endpointHaarPair g).2∈verticalCandidateWindow P L e ratePow comparePow ∧
      VerticalEndpointData m (originalUpperCoefficientPullback J g) (originalGaussGraphPullback g c)
        (centeredSeed Γ g) P W L (P^seedPow*(L/W))
          (e+(u+max nPow (ratePow+2))+e) pp sp := by
  let p := ModerateCorridor.point X.Γ q
  let g := endpointFrame X.c X.d p
  let rg := fixedEndpointFrame anchor X.c X.d p
  let c := fun v : Fin 2→ℝ => X.c (v 0,v 1)
  have hP₀ : 0<P := by linarith
  have hL' : 1≤X.Q.b-X.Q.a := by rwa [X.height]
  have hW' : 1≤X.Q.certificate.prepared.transverse := by rwa [X.width]
  have hWL : X.Q.certificate.prepared.transverse≤X.Q.b-X.Q.a :=
    X.width.trans_le (hVertical.trans_eq X.height.symm)
  obtain ⟨⟨hWidth,hRatio⟩,_,hG⟩ := vertical_certificate_geometry X.Q hP hL' hW' hWL X.index X.index_mem
  have hWidth' : 1≤X.Q.w := hW'.trans hWidth
  rw [X.width] at hRatio
  obtain ⟨hp,hR⟩ := hG q hq
  rw [X.index_frame,X.height] at hR
  have hNear : ∀ᶠ z in 𝓝 p, z∈X.E := X.openE.mem_nhds hp
  have hr : ∀ᶠ z in 𝓝 p, originalNormalPhase F (m-1) ![X.c z,z.1,z.2]=0 :=
    hNear.mono (fun u hu => X.root u hu)
  have hc : ContDiffAt ℝ ∞ X.c p := X.smooth.contDiffAt (X.openE.mem_nhds hp)
  have hκ : originalNormalPhase F m ![X.c p,p.1,p.2]≠0 :=
    abs_pos.mp ((inv_pos.mpr (pow_pos hP₀ _)).trans_le (X.pivot_lower p hp))
  have hrows := wide_physical_rows_actual_tangent hm hk F X.c X.d p (hc.of_le (by decide)) hr hκ (X.null p hp)
  have hFirst : |deriv X.Γ q.1-X.d p|≤P^seedPow*(X.Q.b-X.Q.a) := by
    rw [X.height]
    exact X.seedFirst q hq
  have hHigher (j : ℕ) (h₂ : 2≤j) (hk' : j≤k) :
      |iteratedDeriv j X.Γ q.1|≤P^seedPow*(X.Q.b-X.Q.a)^(3-(j:ℤ)) := by
    rw [X.height]
    exact X.seedHigher q hq j h₂ (by omega)
  have hPrep := prepared_vertical_widths_from_certificate F _ X.Q.certificate hP hWidth' hW hL'
    X.openE X.smooth X.U_nonneg X.Cyy_nonneg X.U_bound X.Cyy_bound hBudget
    X.Q.longitudinal_eq X.width hRatio q hq hΓ g
    (by change X.Γ q.1+q.2=q.2+X.Γ q.1; exact add_comm _ _) rfl rfl hFirst rfl hHigher
  dsimp only at hPrep
  rw [X.height] at hPrep
  have hSeed (J : ℕ) (hJ : J≤2*(k-m+2)) (i : SeedOrder J) :
      |iteratedDeriv (derivativeOrder i) (centeredSeed X.Γ g) 0| * L^derivativeOrder i ≤
        (P^seedPow*(L/W))*W*L^countOrder i := by
    apply vertical_seed_weights (zero_lt_one.trans_le hW) (zero_lt_one.trans_le hL) X.Γ g hΓ _ _ i
    · exact X.seedFirst q hq
    · intro j hj hjJ
      exact X.seedHigher q hq j hj (hjJ.trans hJ)
  have hEnd := vertical_original_tangent_endpoint hm F X.c X.d p X.Γ _ pp sp hc hr
    (X.null p hp) (X.pivot_lower p hp) (X.pivot_upper p hp) (X.coefficient_bound p hp)
    (X.curvature_upper p hp) (X.mixed_lower p hp) hPrep hSeed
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
    (endpointHaarPair rg).2∈_ ∧ VerticalEndpointData _ (originalUpperCoefficientPullback
      (originalUpperCoefficientPullback F anchor) rg) (originalGaussGraphPullback rg
        (originalGaussGraphPullback anchor c)) (centeredSeed (fixedFrameRibbonSeed anchor X.Γ) rg)
      _ _ _ _ _ _ _
  rw [hF₁,hC₁,hΓ₁]
  exact ⟨rfl,hrows,hR,hEnd⟩

end PaperI.VerticalRibbon
