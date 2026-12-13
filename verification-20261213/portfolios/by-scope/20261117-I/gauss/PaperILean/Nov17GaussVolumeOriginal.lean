import PaperILean.Nov17GaussVolumeUniform
import PaperILean.Nov17GaussVolumeSourceAssignment

/-! Paper I I2745–2765 on the original stopped assignment, with one
coefficient-volume loss over every allowed normal order and original
finite-format chart choice. -/

noncomputable section
namespace PaperI.GaussVolume

open Set MeasureTheory GaussAtlas GaussScaleConversion SectionIntervalTransport FixedDRelativeStage
open scoped ENNReal

universe v

abbrev StoppedGaussBoundFamily (k : ℕ) :=
  GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ

/-- The two original chart subsets at a fixed source label and its fixed
dyadic scales, with actual chart witnesses and the exact numerical margins. -/
def OriginalAssignedGaussVolume {k m : ℕ} {P L W : ℝ} {q e : ℕ}
    {bounds : StoppedGaussBoundFamily k} {B : PositiveFrame} {d : Fin 3→ℝ}
    {s : OriginalGaussWindowBounds} {T : ℝ} {schema : GaussCenterlineSchema}
    (G : GaussAssignedVolumeGeometry k m P L W q e bounds B d s T schema) (hmk : m≤k/2) (C : ℕ) : Prop :=
  ∃ Eg Ew : Set (CoefficientSpace k),
    Eg∪Ew=(fun F => originalUpperCoefficientPullback F G.anchor) '' G.phases ∧
    (∀ F∈Eg, G.UsesChart hmk false F) ∧ (∀ F∈Ew, G.UsesChart hmk true F) ∧
    volume Eg≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaGrid k))) ∧
    volume Ew≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaWeighted k m))) ∧
    0<gammaGrid k ∧ 0<gammaWeighted k m ∧ beta k 2≤beta k m ∧
    GaussExponentMargins.chiR k+2<beta k m ∧ (10≤k → GaussExponentMargins.chiR k+4<beta k m)

/-- Complete Gauss coefficient volume, applied to the original all-label
stopped assignment in its original coefficient, strip, and root coordinates. -/
theorem published_original_stopped_gauss_coefficient_volume
    (k b : ℕ) (hk : 6≤k)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) :
    ∃ defect : ℕ, 0<defect ∧
    ∀ (B₀ e Epack winSize winDegree winPow : ℕ)
      (bounds : GaussNormalOrder k→StoppedGaussBoundFamily k),
    ∃ C : ℕ, ∀ (m : GaussNormalOrder k)
      (ι : Type v) [Fintype ι] (B : PositiveFrame) (D d : Fin 3→ℝ)
      (s : OriginalGaussWindowBounds) (δ P Λ d₁ : ℝ)
      (point root : CoefficientSpace k→ι→OriginalGaussPlane)
      (active : CoefficientSpace k→ι→Prop) (fixed : ι→Fin 6→ℝ),
    2≤P → 0≤Λ → (∀ i, 0<d i) → 0<δ →
    OriginalGaussWindowMargins s δ → s.launchNorm≤P^B₀ → (P^B₀)⁻¹≤δ →
    s.defectOut≤(P^defect)⁻¹ →
    0<d₁ → d₁≤1 → (∀ i, 0<D i) → (∀ i, (D i)⁻¹≤2*d₁⁻¹) → B.val=Matrix.diagonal D →
    let T := P^(B₀+5)*d₁⁻¹
    (∀ i, Measurable (fun F => point F i)) →
    (∀ i, Measurable (fun F => root F i)) →
    (∀ i, MeasurableSet {F | active F i}) →
    (∀ F i, active F i → gaussOriginalInner F (m.val-1) 0 B d s
      (gaussModelsAt (gaussStoppedQuadraticFamily k (m.val-1) (bounds m))
        (gaussCutPhaseParams F 0 B s d 0 0 0 T)) (point F i) (root F i) ∧
      relativeMatrixSize (originalGaussLiftFrame (n:=m.val-1) F (point F i) (root F i)) (fixed i)≤P^e) →
    (∀ i S, (2:ℝ)≤S →
      ((Finset.univ.filter (fun j =>
        ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j)≤S)).card : ℝ)≤Λ*S^Epack) →
    ∃ (Piece : Type) (Assign : CoefficientSpace k→ι→Piece→Prop)
      (data : Piece→GaussCommonPieceData (CoefficientSpace k)),
      (∀ i p, MeasurableSet {F | Assign F i p}) ∧
      (∀ F i, active F i → ∃! p, Assign F i p) ∧
      (∀ F i p, Assign F i p → active F i) ∧
      ∀ (source : Set (CoefficientSpace k)) (i : ι) (p : Piece) (L W : ℝ),
      1≤W → W≤L →
      ∀ (Uwin : GaussFixedPhaseWindow k P winSize winDegree winPow),
      (∀ F∈gaussAssignedFixedScalePhases Assign data source i p L W,
        StoppedGaussModelBounds (bounds m) (gaussCutPhaseParams F 0 B s d 0 0 0 T) (P^b)) →
      (∀ F∈gaussAssignedFixedScalePhases Assign data source i p L W,
        originalUpperCoefficientPullback F (fixed i)∈Uwin.phases) →
      ∃ (q : ℕ) (schema : GaussCenterlineSchema)
        (G : GaussAssignedVolumeGeometry k m.val P L W q e (bounds m) B d s T schema),
        G.phases=gaussAssignedFixedScalePhases Assign data source i p L W ∧ G.anchor=fixed i ∧
        G.strip=(data p).strip ∧ G.width=(data p).stripWidth ∧ G.root=(data p).root ∧
        G.chartDomain=(data p).chartDomain ∧ G.region=(data p).endpointRegion ∧
        OriginalAssignedGaussVolume G (Finset.mem_Icc.mp m.property).2 C := by
  classical
  obtain ⟨defect,hDefect,hVolumes⟩ := published_original_gauss_coefficient_volume_uniform k b hk
    hDD hCell hHardt hPath hQE hQuant hNash hPiece
  refine ⟨defect,hDefect,?_⟩
  intro B₀ e Epack winSize winDegree winPow bounds
  choose q _ Tag hFinite schema hGeometry using fun m : GaussNormalOrder k =>
    published_stopped_gauss_fixed_scale_geometry.{v} (Finset.mem_Icc.mp m.property).1
      (Finset.mem_Icc.mp m.property).2 hBez hDD hCAD hCell hCover hHardt hPlain hQE hPiece hMono
      B₀ e Epack (bounds m)
  letI (m : GaussNormalOrder k) : Finite (Tag m) := hFinite m
  let format (m : GaussNormalOrder k) (t : Tag m) : GaussCoefficientVolumeFormat :=
    ⟨q m,e,winSize,winDegree,winPow,schema m t⟩
  obtain ⟨C,volumes⟩ := hVolumes Tag format
  refine ⟨C,?_⟩
  intro m ι _ B D d s δ P Λ d₁ point root active fixed
    hP hΛ hd hδ hGap hH hδpow hDef hd₁ hdOne hD hInv hB T hPoint hRoot hActive hInner hPack
  obtain ⟨Piece,Assign,data,pieceTag,hMeas,hUnique,hAct,_,hPieces⟩ :=
    hGeometry m ι B D d s δ P Λ d₁ point root active fixed
      hP hΛ hd hδ hGap hH hδpow hd₁ hdOne hD hInv hB hPoint hRoot hActive hInner hPack
  refine ⟨Piece,Assign,data,hMeas,hUnique,hAct,?_⟩
  intro source i p L W hW hWL Uwin hBounds hWindow
  obtain ⟨G,hPhases,hAnchor,hStrip,hWidth,hRoot',hChart,hRegion,_⟩ := hPieces source i p L W
  refine ⟨q m,schema m (pieceTag p),G,hPhases,hAnchor,hStrip,hWidth,hRoot',hChart,hRegion,?_⟩
  exact volumes m (pieceTag p) P L W hP hW hWL (bounds m) B d s T hDef hGap.normalOut hGap.curvatureOut G Uwin
    (fun F hF => hBounds F (hPhases ▸ hF)) (fun F hF => hAnchor.symm ▸ hWindow F (hPhases ▸ hF))

end PaperI.GaussVolume
