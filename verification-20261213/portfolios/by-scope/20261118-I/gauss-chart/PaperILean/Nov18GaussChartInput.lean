import PaperILean.Nov18GaussStoppedRoster
import PaperILean.Nov18OriginalHaarWindows

noncomputable section
namespace PaperI.SurfaceAssembly

open Set MeasureTheory GaussVolume GaussAtlas GaussScaleConversion SectionIntervalTransport
open FixedDRelativeStage CollarVolume
open scoped ENNReal

universe v

/-- The original stopped-model format and its powers are fixed before the
thresholds. The normal order and the nine model bound polynomials are actual. -/
structure GaussChartFormat (k : ℕ) where
  order : GaussNormalOrder k
  bounds : StoppedGaussBoundFamily k
  modelPow : ℕ
  launchPow : ℕ
  framePow : ℕ
  packingPow : ℕ
  pivotPow : ℕ

/-- Physical stopped inputs before the area and aspect of any piece are read. -/
structure GaussChartInput {k : ℕ} (C : GaussChartFormat k)
    (ι : Type v) [Fintype ι] (P : ℝ) (fixed : ι→Fin 6→ℝ) where
  B : PositiveFrame
  D : Fin 3→ℝ
  d : Fin 3→ℝ
  window : OriginalGaussWindowBounds
  δ : ℝ
  Λ : ℝ
  d₁ : ℝ
  point : CoefficientSpace k→ι→OriginalGaussPlane
  root : CoefficientSpace k→ι→OriginalGaussPlane
  active : CoefficientSpace k→ι→Prop
  pack_nonneg : 0≤Λ
  d_pos : ∀ i,0<d i
  radius_pos : 0<δ
  margins : OriginalGaussWindowMargins window δ
  launch : window.launchNorm≤P^C.launchPow
  radius : (P^C.launchPow)⁻¹≤δ
  d₁_pos : 0<d₁
  d₁_le : d₁≤1
  D_pos : ∀ i,0<D i
  D_inv : ∀ i,(D i)⁻¹≤2*d₁⁻¹
  diagonal : B.val=Matrix.diagonal D
  point_borel : ∀ i,Measurable (fun F => point F i)
  root_borel : ∀ i,Measurable (fun F => root F i)
  active_borel : ∀ i,MeasurableSet {F | active F i}
  inner : ∀ F i,active F i →
    gaussOriginalInner F (C.order.val-1) 0 B d window
      (gaussModelsAt (gaussStoppedQuadraticFamily k (C.order.val-1) C.bounds)
        (gaussCutPhaseParams F 0 B window d 0 0 0 (P^(C.launchPow+5)*d₁⁻¹))) (point F i) (root F i) ∧
      relativeMatrixSize (originalGaussLiftFrame (n:=C.order.val-1) F (point F i) (root F i)) (fixed i)≤P^C.framePow
  packing : ∀ i S,(2:ℝ)≤S →
    ((Finset.univ.filter (fun j => ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j)≤S)).card : ℝ)
      ≤Λ*S^C.packingPow

/-- The actual assignment at all scales; its cut pieces and labels are retained. -/
structure GaussChartAssignment {k : ℕ} {ι : Type v} (active : CoefficientSpace k→ι→Prop) where
  Piece : Type
  assign : CoefficientSpace k→ι→Piece→Prop
  data : Piece→GaussCommonPieceData (CoefficientSpace k)
  measurable : ∀ i p,MeasurableSet {F | assign F i p}
  unique_piece : ∀ F i,active F i → ∃! p,assign F i p
  active_of_mem : ∀ F i p,assign F i p → active F i

def GaussChartAssignment.phases {k : ℕ} {ι : Type v} {active : CoefficientSpace k→ι→Prop}
    (Y : GaussChartAssignment active) (source : Set (CoefficientSpace k)) (i : ι) (L W : ℝ) :
    Set (CoefficientSpace k) := gaussAssignedAllPiecesAtScale Y.assign Y.data source i L W

def GaussChartInput.pointBounds {k : ℕ} {ι : Type v} [Fintype ι]
    {C : GaussChartFormat k} {P : ℝ} {fixed : ι→Fin 6→ℝ} (X : GaussChartInput C ι P fixed)
    (F : CoefficientSpace k) (i : ι) : Prop :=
  StoppedGaussModelBounds C.bounds
      (gaussCutPhaseParams F 0 X.B X.window X.d 0 0 0 (P^(C.launchPow+5)*X.d₁⁻¹)) (P^C.modelPow) ∧
    coefficientEuclideanNorm (originalUpperCoefficientPullback F (fixed i))≤P^C.pivotPow ∧
    (P^C.pivotPow)⁻¹≤originalHaarPhysicalLeastSingularValue .H (originalUpperCoefficientPullback F (fixed i))

/-- Occupied original pieces and their actual stopped root, strip, physical
chart and endpoint region, with their admissible positive assigned scales. -/
def GaussChartInput.realizes {k : ℕ} {ι : Type v} [Fintype ι]
    {C : GaussChartFormat k} {P : ℝ} {fixed : ι→Fin 6→ℝ} (X : GaussChartInput C ι P fixed)
    (Y : GaussChartAssignment X.active) : Prop :=
  let T := P^(C.launchPow+5)*X.d₁⁻¹
  ∃ q : ℕ, (∀ F, {p | ∃ i, Y.assign F i p}.Finite ∧
          ({p | ∃ i, Y.assign F i p}.ncard : ℝ)≤P^q*(planarLogSize T)^q) ∧
    ∀ (source : Set (CoefficientSpace k)) (i : ι) (p : Y.Piece) (L W : ℝ),
      ∃ schema : GaussCenterlineSchema,
      ∃ G : GaussAssignedVolumeGeometry k C.order.val P L W q C.framePow C.bounds X.B X.d X.window T schema,
        G.phases=gaussAssignedFixedScalePhases Y.assign Y.data source i p L W ∧ G.anchor=fixed i ∧
        G.strip=(Y.data p).strip ∧ G.width=(Y.data p).stripWidth ∧ G.root=(Y.data p).root ∧
        G.chartDomain=(Y.data p).chartDomain ∧ G.region=(Y.data p).endpointRegion ∧
        ∀ F∈G.phases, 1≤W ∧ W≤L

theorem GaussChartInput.scales_of_assignment {k : ℕ} {ι : Type v} [Fintype ι]
    {C : GaussChartFormat k} {P : ℝ} {fixed : ι→Fin 6→ℝ} {X : GaussChartInput C ι P fixed}
    {Y : GaussChartAssignment X.active} (h : X.realizes Y) {F : CoefficientSpace k} {i : ι}
    {p : Y.Piece} (hF : Y.assign F i p) : 1≤(Y.data p).W F ∧ (Y.data p).W F≤(Y.data p).L F := by
  obtain ⟨_,_,hc⟩ := h
  obtain ⟨_,G,hG,_,_,_,_,_,_,hw⟩ := hc univ i p ((Y.data p).L F) ((Y.data p).W F)
  exact hw F (hG.symm ▸ (show F∈gaussAssignedFixedScalePhases Y.assign Y.data univ i p _ _ from
    ⟨mem_univ _,hF,rfl,rfl⟩))

/-- Constants precede the physical parameters; one assignment precedes all
source subsets, fixed labels and dyadic pairs. -/
theorem stopped_gauss_chart {k : ℕ} (hk : 10≤k) (C : GaussChartFormat k)
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) :
    ∃ defect loss : ℕ, ∀ (ι : Type v) [Fintype ι] {P : ℝ}, 2≤P → ∀ (fixed : ι→Fin 6→ℝ)
      (X : GaussChartInput C ι P fixed), X.window.defectOut≤(P^defect)⁻¹ →
      ∃ Y : GaussChartAssignment X.active, X.realizes Y ∧ ∀ (source : Set (CoefficientSpace k)) (i : ι) (L W : ℝ),
        1≤W → W≤L → (∀ F∈Y.phases source i L W, X.pointBounds F i) →
        volume (Y.phases source i L W)≤ENNReal.ofReal (P^loss*(L*W)^(-((chi k:ℝ)+4))) := by
  obtain ⟨s,d,hWin⟩ := uniform_original_pivot_windows k .H hQE
  obtain ⟨defect,_,h⟩ := stopped_gauss_all_piece_area_and_geometry.{v} k C.order.val C.modelPow hk
    (Finset.mem_Icc.mp C.order.property).1 (Finset.mem_Icc.mp C.order.property).2
    hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono
  obtain ⟨loss,h⟩ := h C.launchPow C.framePow C.packingPow s d C.pivotPow C.bounds
  refine ⟨defect,loss,?_⟩
  intro ι _ P hP fixed X hDef
  obtain ⟨Piece,assign,data,hM,hU,hA,hGeo,hV⟩ := h ι X.B X.D X.d X.window X.δ P X.Λ X.d₁ X.point X.root X.active fixed
    hP X.pack_nonneg X.d_pos X.radius_pos X.margins X.launch X.radius hDef X.d₁_pos X.d₁_le X.D_pos
    X.D_inv X.diagonal X.point_borel X.root_borel X.active_borel X.inner X.packing
  let Y : GaussChartAssignment X.active := ⟨Piece,assign,data,hM,hU,hA⟩
  refine ⟨Y,hGeo,?_⟩
  intro source i L W hW hLW hB
  obtain ⟨atoms,hn,hd,hf,hw⟩ := hWin (P^C.pivotPow) (P^C.pivotPow)⁻¹
  have hp : 0≤P := by linarith
  let win : GaussFixedPhaseWindow k P s d C.pivotPow :=
    ⟨_,hw,atoms,hn,hd,hf,fun F hF => by rw [Real.rpow_natCast]; exact hF.1,
      fun F hF => by rw [Real.rpow_neg hp,Real.rpow_natCast]; exact hF.2⟩
  have hv := hV source i L W hW hLW win (fun F hF => (hB F hF).1) (fun F hF => (hB F hF).2)
  rw [WideRibbon.original_upper_pullback_volume] at hv
  exact hv

end PaperI.SurfaceAssembly
