import PaperILean.Nov18NullRealScales
import PaperILean.Nov18GaussChartFamily
import PaperILean.Nov18SurfaceSchemaUnion

noncomputable section
namespace PaperI.SurfaceAssembly
open Set MeasureTheory CommonNullAssignment SurfaceExponentMargins GaussVolume
open scoped ENNReal BigOperators

/-- The pooled event in the complete normalized coefficient space of the original
label. All original assignment slots at the two specified scales contribute. -/
def assignedSurfaceCoefficients {k : ℕ} (anchor : Fin 6→ℝ)
    {ν γ : Type} (null : ν→Set (CoefficientSpace k)) (gauss : γ→Set (CoefficientSpace k)) :
    Set (CoefficientSpace k) :=
  (fun F => originalUpperCoefficientPullback F anchor) '' ((⋃ a,null a) ∪ ⋃ b,gauss b)

/-- All admissible normal orders and both real root charts are indexed before
any threshold or original label. The finite root and chart catalogs may vary
with the order. Gauss inputs allow either signature of the graph Hessian. -/
theorem original_common_surface_tail {k : ℕ} (hk : 10≤k)
    (NT : GaussNormalOrder k → Bool → Type) [∀ m s,Fintype (NT m s)]
    (GT : GaussNormalOrder k → Type) [∀ m,Fintype (GT m)]
    (NF : ∀ j : (Σ m, Σ s,NT m s), {C : NullChartFormat k // C.order=j.1.val})
    (GF : ∀ j : (Σ m,GT m), {C : GaussChartFormat k // C.order=j.1})
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) :
    ∃ defect loss : ℕ, ∀ {P : ℝ}, 2≤P →
      ∀ (labels : Finset ℕ) (fixed : ℕ→Fin 6→ℝ)
      (XN : ∀ j,NullChartInput (NF j).val ℕ P fixed)
      (XG : ∀ j,GaussChartInput (GF j).val (↥labels) P (fun i => fixed i.val)),
      (∀ j,(XN j).δ≤(P^defect)⁻¹) →
      (∀ j,(XG j).window.defectOut≤(P^defect)⁻¹) →
      ∃ (YN : ∀ j,NullChartAssignment (XN j)) (YG : ∀ j,GaussChartAssignment (XG j).active),
      (∀ j,(XG j).realizes (YG j)) ∧
      ∀ (sourceN : ∀ j, Set (NF j).val.parameters) (sourceG : (Σ m,GT m)→Set (CoefficientSpace k))
      (i : ↥labels) (L W : ℝ), 1≤W → W≤L →
      (∀ j, ∀ p∈sourceN j,(XN j).sheet p) →
      (∀ j, ∀ F∈(YN j).phasesAtLengths (sourceN j) i.val L W,(XN j).pointBounds F i.val) →
      (∀ j, ∀ F∈(YG j).areaAspectPhases (sourceG j) i (L*W) (L/W),(XG j).pointBounds F i) →
      let E := assignedSurfaceCoefficients (fixed i.val)
        (fun j => (YN j).phasesAtLengths (sourceN j) i.val L W) (fun j => (YG j).areaAspectPhases (sourceG j) i (L*W) (L/W))
      volume E≤ENNReal.ofReal (P^loss*(L*W)^(-(chi k:ℝ)-7/2)*(L/W)^(-(1/2:ℝ))) ∧
      ∀ (p : PhysicalSpace) (M : Matrix (Fin 3) (Fin 3) ℝ), M.det≠0 →
        volume ((affineCoefficientMap k p M) ⁻¹' E) =
          ENNReal.ofReal (|M.det|^(-(chi k:ℝ))) * volume E := by
  classical
  obtain ⟨d,c,H⟩ := original_null_chart_family_at_lengths (ι:=ℕ) hk (fun j => (NF j).val)
    hDD hCover hCell hPath hHardt hPlain hQE hQuant hNash hPiece
  obtain ⟨d',c',G⟩ := stopped_gauss_chart_family hk (fun j => (GF j).val)
    hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono
  refine ⟨max d d',max c c'+1,?_⟩
  intro P hP labels fixed XN XG hDN hDG
  have hp : 1≤P := by linarith
  have hpp : 0<P := by linarith
  have small {b : ℕ} (hb : b≤max d d') : (P^(max d d'))⁻¹≤(P^b)⁻¹ :=
    inv_anti₀ (pow_pos hpp _) (pow_le_pow_right₀ hp hb)
  obtain ⟨YN,hN⟩ := H hP fixed XN (fun j => (hDN j).trans (small (le_max_left _ _)))
  obtain ⟨YG,hGeo,hG⟩ := G (↥labels) hP (fun i => fixed i.val) XG
    (fun j => (hDG j).trans (small (le_max_right _ _)))
  refine ⟨YN,YG,hGeo,?_⟩
  intro sourceN sourceG i L W hW hLW hSheet hPN hPG E
  let N := ⋃ j,(YN j).phasesAtLengths (sourceN j) i.val L W
  let R := ⋃ j,(YG j).areaAspectPhases (sourceG j) i (L*W) (L/W)
  have hn : volume N≤_ := hN sourceN i.val L W hSheet hPN
  have hg : volume R≤_ := hG sourceG i L W hW hLW hPG
  have hE : volume E=volume (N∪R) := WideRibbon.original_upper_pullback_volume (fixed i.val) _
  have hs := Real.rpow_nonneg (mul_nonneg (zero_le_one.trans (hW.trans hLW)) (zero_le_one.trans hW)) (-((chi k:ℝ)+4))
  have bound (b : ℕ) (hb : b≤max c c') : P^b*(L*W)^(-((chi k:ℝ)+4))≤P^(max c c')*(L*W)^(-((chi k:ℝ)+4)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hb) hs
  have hArea : volume E≤ENNReal.ofReal (P^(max c c'+1)*(L*W)^(-((chi k:ℝ)+4))) := by
    rw [hE]
    refine (measure_union_le N R).trans ((add_le_add (hn.trans (ENNReal.ofReal_le_ofReal (bound c (le_max_left _ _))))
      (hg.trans (ENNReal.ofReal_le_ofReal (bound c' (le_max_right _ _))))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),pow_succ]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (mul_nonneg (pow_nonneg hpp.le (max c c')) hs)]
  refine ⟨hArea.trans (ENNReal.ofReal_le_ofReal ?_),fun p M hM => original_surface_frame_measure p M hM E⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (assigned_aspect hW hLW k) (by positivity)

end PaperI.SurfaceAssembly
