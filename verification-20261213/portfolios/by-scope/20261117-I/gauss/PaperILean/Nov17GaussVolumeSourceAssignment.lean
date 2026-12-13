import PaperILean.Nov17GaussVolumeGeometry

/-! Restrict the actual stopped Gauss assignment to one original label,
one piece, and its exact rounded scales. The strip, selected lift and
endpoint region in the volume calculation are the actual assigned ones. -/

noncomputable section
namespace PaperI.GaussVolume
open Set MeasureTheory Metric SectionIntervalTransport FixedDRelativeStage
open scoped Matrix
universe v

def gaussAssignedFixedScalePhases {k : ℕ} {ι : Type v} {Piece : Type}
    (Assign : CoefficientSpace k → ι → Piece → Prop)
    (data : Piece → GaussCommonPieceData (CoefficientSpace k))
    (source : Set (CoefficientSpace k)) (i : ι) (p : Piece) (L W : ℝ) :
    Set (CoefficientSpace k) :=
  {F ∈ source | Assign F i p ∧ (data p).L F=L ∧ (data p).W F=W}

private theorem gauss_assigned_volume_geometry_at_fixed_scales {k m : ℕ} {C e : ℕ} {P : ℝ}
    {ι : Type v} {Piece : Type}
    (Assign : CoefficientSpace k → ι → Piece → Prop)
    (data : Piece → GaussCommonPieceData (CoefficientSpace k))
    (fixed : ι → Fin 6 → ℝ)
    (bounds : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ)
    (B : PositiveFrame) (d : Fin 3 → ℝ) (s : OriginalGaussWindowBounds) (T : ℝ)
    (i : ι) (p : Piece) (schema : GaussCenterlineSchema)
    (hGraph : ∀ F, Assign F i p → schema.Realizes (data p).strip F)
    (hAssigned : ∀ F, Assign F i p →
      let D := data p
      let L := D.L F
      let W := D.W F
      let strip := D.strip.strip F D.stripWidth
      1≤W ∧ W≤L ∧ L*W/P^C≤volume.real strip ∧
      D.strip.PhysicalPreparedAt (2*k) (P^C) L F ∧
      GaussStripPhysicalScales D.strip F L W D.stripWidth (P^C) ∧
      LipschitzOnWith 1 (fun x => D.strip.graph (F,x)) (Icc (D.strip.left F) (D.strip.right F)) ∧
      ContinuousOn (D.root F) (D.chartDomain F) ∧
      strip⊆(WithLp.equiv 2 (Fin 2→ℝ)).symm '' (D.chartDomain F) ∧ strip⊆D.endpointRegion F ∧
      (∀ z∈strip, let a := (WithLp.equiv 2 (Fin 2→ℝ)) z
        D.root F a∈originalGaussRegularRootSet F (m-1) (a 0) (a 1) ∧
        gaussOriginalOuter F (m-1) 0 B d s
          (gaussModelsAt (gaussStoppedQuadraticFamily k (m-1) bounds)
            (gaussCutPhaseParams F 0 B s d 0 0 0 T)) a (D.root F a)) ∧
      originalGaussCandidateProjection (fun _ : Unit => fixed i)
        (fun _ => {g | originalGaussProjection g∈D.endpointRegion F})⊆
          closedBall 0 ((2*P^e+2)*L)) :
    ∀ (source : Set (CoefficientSpace k)) (L W : ℝ),
    ∃ G : GaussAssignedVolumeGeometry k m P L W C e bounds B d s T schema,
      G.phases=gaussAssignedFixedScalePhases Assign data source i p L W ∧
      G.anchor=fixed i ∧ G.strip=(data p).strip ∧ G.width=(data p).stripWidth ∧
      G.root=(data p).root ∧ G.chartDomain=(data p).chartDomain ∧ G.region=(data p).endpointRegion ∧
      ∀ F∈G.phases, 1≤W ∧ W≤L := by
  intro source L W
  let D := data p
  let phase := gaussAssignedFixedScalePhases Assign data source i p L W
  have hAt (F : CoefficientSpace k) (hF : F∈phase) :
      1≤W ∧ W≤L ∧ L*W/P^C≤volume.real (D.strip.strip F D.stripWidth) ∧
      D.strip.PhysicalPreparedAt (2*k) (P^C) L F ∧
      GaussStripPhysicalScales D.strip F L W D.stripWidth (P^C) ∧
      LipschitzOnWith 1 (fun x => D.strip.graph (F,x)) (Icc (D.strip.left F) (D.strip.right F)) ∧
      ContinuousOn (D.root F) (D.chartDomain F) ∧
      D.strip.strip F D.stripWidth⊆(WithLp.equiv 2 (Fin 2→ℝ)).symm '' (D.chartDomain F) ∧
      D.strip.strip F D.stripWidth⊆D.endpointRegion F ∧
      (∀ z∈D.strip.strip F D.stripWidth, let a := (WithLp.equiv 2 (Fin 2→ℝ)) z
        D.root F a∈originalGaussRegularRootSet F (m-1) (a 0) (a 1) ∧
        gaussOriginalOuter F (m-1) 0 B d s
          (gaussModelsAt (gaussStoppedQuadraticFamily k (m-1) bounds)
            (gaussCutPhaseParams F 0 B s d 0 0 0 T)) a (D.root F a)) ∧
      originalGaussCandidateProjection (fun _ : Unit => fixed i)
        (fun _ => {g | originalGaussProjection g∈D.endpointRegion F})⊆closedBall 0 ((2*P^e+2)*L) := by
    obtain ⟨_,ha,hL,hW⟩ := hF
    exact hL ▸ hW ▸ hAssigned F ha
  let G : GaussAssignedVolumeGeometry k m P L W C e bounds B d s T schema := {
    phases := phase
    anchor := fixed i
    strip := D.strip
    width := D.stripWidth
    root := D.root
    chartDomain := D.chartDomain
    region := D.endpointRegion
    centerline := fun F hF => hGraph F hF.2.1
    prepared := fun F hF => (hAt F hF).2.2.2.1
    slope := fun F hF => (hAt F hF).2.2.2.2.2.1
    scales := fun F hF => (hAt F hF).2.2.2.2.1
    area := fun F hF => (hAt F hF).2.2.1
    chartContinuous := fun F hF => (hAt F hF).2.2.2.2.2.2.1
    chartContains := fun F hF => (hAt F hF).2.2.2.2.2.2.2.1
    regionContains := fun F hF => (hAt F hF).2.2.2.2.2.2.2.2.1
    retained := fun F hF => (hAt F hF).2.2.2.2.2.2.2.2.2.1
    candidate := fun F hF => (hAt F hF).2.2.2.2.2.2.2.2.2.2 }
  exact ⟨G,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun F hF => ⟨(hAt F hF).1,(hAt F hF).2.1⟩⟩

theorem published_stopped_gauss_fixed_scale_geometry {k m : ℕ} (hm : 2≤m) (hmk : m≤k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition) (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (B₀ e E : ℕ)
    (bounds : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ) :
    ∃ C : ℕ, 0<C ∧
    ∃ (Tag : Type) (_ : Finite Tag) (schema : Tag → GaussCenterlineSchema),
    ∀ (ι : Type v) [Fintype ι] (B : PositiveFrame) (D d : Fin 3→ℝ)
      (s : OriginalGaussWindowBounds) (δ P Λ d₁ : ℝ)
      (point root : CoefficientSpace k → ι → OriginalGaussPlane)
      (active : CoefficientSpace k → ι → Prop) (fixed : ι → Fin 6→ℝ),
    2≤P → 0≤Λ → (∀ i, 0<d i) → 0<δ →
    OriginalGaussWindowMargins s δ → s.launchNorm≤P^B₀ → (P^B₀)⁻¹≤δ →
    0<d₁ → d₁≤1 → (∀ i, 0<D i) → (∀ i, (D i)⁻¹≤2*d₁⁻¹) → B.val=Matrix.diagonal D →
    let T := P^(B₀+5)*d₁⁻¹
    (∀ i, Measurable (fun F => point F i)) → (∀ i, Measurable (fun F => root F i)) →
    (∀ i, MeasurableSet {F | active F i}) →
    (∀ F i, active F i → gaussOriginalInner F (m-1) 0 B d s
      (gaussModelsAt (gaussStoppedQuadraticFamily k (m-1) bounds)
        (gaussCutPhaseParams F 0 B s d 0 0 0 T)) (point F i) (root F i) ∧
      relativeMatrixSize (originalGaussLiftFrame (n:=m-1) F (point F i) (root F i)) (fixed i)≤P^e) →
    (∀ i S, (2:ℝ)≤S →
      ((Finset.univ.filter (fun j =>
        ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j)≤S)).card : ℝ)≤Λ*S^E) →
    ∃ (Piece : Type) (Assign : CoefficientSpace k → ι → Piece → Prop)
      (data : Piece → GaussCommonPieceData (CoefficientSpace k)) (pieceTag : Piece→Tag),
      (∀ i p, MeasurableSet {F | Assign F i p}) ∧
      (∀ F i, active F i → ∃! p, Assign F i p) ∧
      (∀ F i p, Assign F i p → active F i) ∧
      (∀ F, {p | ∃ i, Assign F i p}.Finite ∧
        ({p | ∃ i, Assign F i p}.ncard : ℝ)≤P^C*(planarLogSize T)^C) ∧
      ∀ (source : Set (CoefficientSpace k)) (i : ι) (p : Piece) (L W : ℝ),
      ∃ G : GaussAssignedVolumeGeometry k m P L W C e bounds B d s T (schema (pieceTag p)),
        G.phases=gaussAssignedFixedScalePhases Assign data source i p L W ∧
        G.anchor=fixed i ∧ G.strip=(data p).strip ∧ G.width=(data p).stripWidth ∧
        G.root=(data p).root ∧ G.chartDomain=(data p).chartDomain ∧ G.region=(data p).endpointRegion ∧
        ∀ F∈G.phases, 1≤W ∧ W≤L := by
  obtain ⟨C,hC,Tag,hFinite,schema,hAssign⟩ := published_paperI_gauss_stopped_assignment_envelope.{v}
    hm hmk hBez hDD hCAD hCell hCover hHardt hPlain hQE hPiece hMono (2*k) B₀ e E bounds
  refine ⟨C,hC,Tag,hFinite,schema,?_⟩
  intro ι _ B D d s δ P Λ d₁ point root active fixed
    hP hΛ hd hδ hGap hH hδpow hd₁ hdOne hD hInv hB T hPoint hRoot hActive hInner hPack
  obtain ⟨Piece,Assign,data,pieceTag,hMeas,hUnique,hAct,hGraph,hPieceData⟩ :=
    hAssign (CoefficientSpace k) ι id B D d s δ P Λ d₁ point root active fixed
      hP hΛ hd hδ hGap hH hδpow hd₁ hdOne hD hInv hB measurable_id hPoint hRoot hActive hInner hPack
  refine ⟨Piece,Assign,data,pieceTag,hMeas,hUnique,hAct,fun F => ⟨(hPieceData F).1,(hPieceData F).2.1⟩,?_⟩
  intro source i p L W
  apply gauss_assigned_volume_geometry_at_fixed_scales Assign data fixed bounds B d s T i p (schema (pieceTag p))
    (fun F hi => hGraph p F ⟨i,hi⟩) _ source L W
  intro F hi
  obtain ⟨hW,hWL,_,hArea,hPrep,hScales,hSlope,_,_,_,hContinuous,_,hContains,hRegion,hRetained,hCandidate⟩ :=
    (hPieceData F).2.2 p i hi
  exact ⟨hW,hWL,hArea,hPrep,hScales,hSlope,hContinuous,hContains,hRegion,hRetained,hCandidate⟩

end PaperI.GaussVolume
