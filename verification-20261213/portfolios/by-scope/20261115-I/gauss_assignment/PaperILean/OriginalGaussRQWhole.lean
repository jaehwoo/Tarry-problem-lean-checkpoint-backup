import PaperILean.OriginalGaussRQQuadraticModel
import PaperILean.OriginalGaussRQPhysicalCarrier

/-! Paper I I1268-I1275, from the actual original quadratic model window and
finite indexed RQ carrier. Every numerical realization uses the same formula. -/
noncomputable section
namespace PaperI
open Set Metric MeasureTheory FirstOrder SectionIntervalTransport FixedDRelativeStage
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
universe u v

theorem published_paperI_gauss_assignment {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition) (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N B₀ e E : ℕ)
    (Wref : Set (GaussQuadraticWindowVariables k → ℝ))
    (hWref : (univ : Set ℝ).Definable Language.ring Wref) :
    let family := gaussQuadraticFamilyWithWindow k Wref
    ∃ C : ℕ, 0 < C ∧
    ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Fintype ι]
      (F : Ω → CoefficientSpace k) (B : PositiveFrame) (D d : Fin 3 → ℝ)
      (s : OriginalGaussWindowBounds) (δ P Λ d₁ : ℝ)
      (point root : Ω → ι → OriginalGaussPlane) (active : Ω → ι → Prop) (fixed : ι → Fin 6 → ℝ),
    2 ≤ P → 0 ≤ Λ → (∀ i, 0 < d i) → 0 < δ →
    OriginalGaussWindowMargins s δ → s.launchNorm ≤ P^B₀ → (P^B₀)⁻¹ ≤ δ →
    0 < d₁ → d₁ ≤ 1 → (∀ i, 0 < D i) → (∀ i, (D i)⁻¹ ≤ 2*d₁⁻¹) → B.val = Matrix.diagonal D →
    let T := P^(B₀+5)*d₁⁻¹
    Measurable F → (∀ i, Measurable (fun ω => point ω i)) → (∀ i, Measurable (fun ω => root ω i)) →
    (∀ i, MeasurableSet {ω | active ω i}) →
    (∀ ω i, active ω i → gaussOriginalInner (F ω) (m-1) 0 B d s
        (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) (point ω i) (root ω i) ∧
      relativeMatrixSize
        (originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)) (fixed i) ≤ P^e) →
    (∀ i S, (2:ℝ) ≤ S → ((Finset.univ.filter (fun j =>
      ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ) ≤ Λ*S^E) →
    ∃ (Piece : Type) (Assign : Ω → ι → Piece → Prop) (data : Piece → GaussCommonPieceData Ω),
      (∀ i p, MeasurableSet {ω | Assign ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, Assign ω i p) ∧
      (∀ ω i p, Assign ω i p → active ω i) ∧
      ∀ ω, {p : Piece | ∃ i, Assign ω i p}.Finite ∧
        ({p : Piece | ∃ i, Assign ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize T)^C ∧
        ∀ p i, Assign ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ D.S ω/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          {j | Assign ω j p}.Finite ∧ ({j | Assign ω j p}.ncard : ℝ) ≤ P^C*Λ*D.S ω ∧
          IsOpen (D.chartDomain ω) ∧ ContinuousOn (D.root ω) (D.chartDomain ω) ∧
          D.root ω (point ω i) = root ω i ∧
          strip ⊆ (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' (D.chartDomain ω) ∧ strip ⊆ D.endpointRegion ω ∧
          (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2 → ℝ)) z
            D.root ω a ∈ originalGaussRegularRootSet (F ω) (m-1) (a 0) (a 1) ∧
            gaussOriginalOuter (F ω) (m-1) 0 B d s
              (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) a (D.root ω a)) ∧
          let S := originalGaussCandidateProjection (fun _ : Unit => fixed i)
            (fun _ => {g | originalGaussProjection g ∈ D.endpointRegion ω})
          volume S ≤ ENNReal.ofReal (P^C*L^2) ∧ volume S ≠ ⊤ ∧ volume.real S ≤ P^C*L^2 := by
  classical
  intro family
  obtain ⟨C,hC,hAssign⟩ := published_gauss_RQ_family_assignment.{u,v}
    hm hmk hBez hDD hCAD hCell hCover hHardt hPlain hQE hPiece hMono N B₀ e E family
    (gauss_quadratic_family_definable k Wref hWref)
  refine ⟨C,hC,?_⟩
  intro Ω ι _ _ F B D d s δ P Λ d₁ point root active fixed hP hΛ hd hδ hGap hH hδpow
    hd₁ hdOne hD hInv hB T hF hPoint hRoot hActive hInner hPack
  let K := max 1 δ⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  have hKD : K⁻¹ ≤ δ := by
    have h := inv_anti₀ (inv_pos.mpr hδ) (le_max_right (1:ℝ) δ⁻¹)
    simpa only [inv_inv] using h
  have hP1 : 1 ≤ P := by linarith
  have hKP : K ≤ P^B₀ := by
    apply max_le
    · exact one_le_pow₀ hP1
    · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos (by linarith : 0 < P) _)) hδpow
  have hT : 0 ≤ T := by dsimp [T]; positivity
  apply hAssign Ω ι F 0 B s d K δ T P Λ point root active fixed hP hT hΛ hd hK hδ hKD
    hGap hH hKP hδpow hF hPoint hRoot hActive _ hPack
  intro ω i hi
  obtain ⟨hI,hR⟩ := hInner ω i hi
  have hBox := gauss_RQ_carrier_at_inner_lift (F ω) B D d s
    (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) (point ω i) (root ω i)
    P d₁ B₀ hP hd₁ hdOne hD hInv hB hH hI
  exact ⟨hI,hBox.2.2.1,hR⟩

end PaperI
