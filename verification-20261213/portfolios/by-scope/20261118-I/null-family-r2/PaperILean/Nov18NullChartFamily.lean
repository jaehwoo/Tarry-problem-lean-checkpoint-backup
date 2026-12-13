import PaperILean.Nov18NullChartInput
import PaperILean.Nov18NullAssignedArea
import PaperILean.Nov18SurfaceSchemaUnion

noncomputable section
namespace PaperI.SurfaceAssembly
open Set MeasureTheory CommonNullAssignment BoundedCharacteristic
open scoped ENNReal BigOperators

/-- The actual common allocation is simultaneous in the original labels.
The input and the allocation precede every source restriction, fixed label
and assigned scale in the bound. -/
theorem original_null_chart {k : ℕ} {ι : Type} [DecidableEq ι] (hk : 10≤k) (C : NullChartFormat k)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCover : PublishedFiniteConnectedCover) (hCells : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hQuant : PublishedQuantitativeRealQE) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ defect loss : ℕ, ∀ {P : ℝ}, 2≤P → ∀ (fixed : ι→Fin 6→ℝ) (X : NullChartInput C ι P fixed),
      X.δ≤(P^defect)⁻¹ → ∃ Y : NullChartAssignment X,
        ∀ (source : Set C.parameters) (i : ι) (A : NullScale),
        (∀ p∈source,X.sheet p) → (∀ J∈Y.phases source i A,X.pointBounds J i) →
        volume (Y.phases source i A)≤ENNReal.ofReal (P^loss*A.S^(-((chi k:ℝ)+4))) := by
  letI : Fintype C.σ := C.finite
  obtain ⟨z,hz⟩ := original_common_null_assignment_from_rq_with_width (ι:=ι)
    hDD hQuant hCover hPlain hQE hNash hPiece (by omega : 1≤k) C.family
    (2*k+1) C.K C.mPow C.scalePow C.ratePow C.widthPow C.sizePow C.physPow C.qPow C.compPow
    C.Cf C.normPow C.radiusPow C.areaPow C.framePow C.packPow C.C₀ C.cutPow C.cutoff_nonneg
  obtain ⟨d,l,h⟩ := null_assigned_area (ι:=ι) hk z C.ratePow C.compPow C.sizePow C.K C.amplitudePow
    C.pivotPow C.slopePow C.windowPow C.mPow hCells hPath hHardt hQE hNash hPiece hPlain hQuant
  refine ⟨d,l,?_⟩
  intro P hP fixed X hδ
  obtain ⟨R,hRead,hWidth⟩ := hz X.localScale X.rq X.labels X.rep fixed X.core
  let Y : NullChartAssignment X := ⟨z,R,hRead,hWidth⟩
  refine ⟨Y,?_⟩
  intro source i A hSheet hPt
  have hmin : 1≤X.m₀ := (one_le_pow₀ (by linarith : 1≤P)).trans (X.localScale.cutoff_lower.trans X.localScale.cutoff_le)
  exact h C.order C.order_low C.order_high hP hδ hmin X.localScale.m_upper C.family R hRead hWidth
    X.amplitude_bound X.curvature_bound source i A hSheet (fun J hJ => (hPt J hJ).1)
    (fun J hJ => (hPt J hJ).2.1) (fun J hJ => (hPt J hJ).2.2)

end PaperI.SurfaceAssembly

namespace PaperI.SurfaceAssembly
open Set MeasureTheory CommonNullAssignment
open scoped ENNReal BigOperators

/-- Both real isotropic chart signs and their normal orders may have different
original parameter spaces. All charts carry one initial physical frame family.
Their original assignments precede the label, dyadic scales and source sets. -/
theorem original_null_chart_family {k : ℕ} {ι γ : Type} [DecidableEq ι] [Fintype γ]
    (hk : 10≤k) (C : γ→NullChartFormat k)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCover : PublishedFiniteConnectedCover) (hCells : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hQuant : PublishedQuantitativeRealQE) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ defect loss : ℕ, ∀ {P : ℝ}, 2≤P → ∀ (fixed : ι→Fin 6→ℝ)
      (X : ∀ j,NullChartInput (C j) ι P fixed), (∀ j,(X j).δ≤(P^defect)⁻¹) →
      ∃ Y : ∀ j,NullChartAssignment (X j),
        ∀ (source : ∀ j, Set (C j).parameters) (i : ι) (A : NullScale),
        (∀ j, ∀ p∈source j,(X j).sheet p) →
        (∀ j, ∀ J∈(Y j).phases (source j) i A,(X j).pointBounds J i) →
        volume (⋃ j,(Y j).phases (source j) i A)≤ENNReal.ofReal (P^loss*A.S^(-((chi k:ℝ)+4))) := by
  classical
  choose d c H using fun j => original_null_chart (ι:=ι) hk (C j)
    hDD hCover hCells hPath hHardt hPlain hQE hQuant hNash hPiece
  let D := ∑ j,d j
  refine ⟨D,(∑ j,c j)+Fintype.card γ,?_⟩
  intro P hP fixed X hδ
  have hp : 1≤P := by linarith
  have spec (j : γ) := H j hP fixed (X j) ((hδ j).trans
    (inv_anti₀ (pow_pos (by linarith : 0<P) _) (pow_le_pow_right₀ hp
      (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ j) : d j≤D))))
  choose Y hY using spec
  refine ⟨Y,?_⟩
  intro source i A hs hJ
  exact (surface_schema_union _ (fun j => (Y j).phases (source j) i A) c A hP
    (Set.Subset.rfl) (fun j => hY j (source j) i A (hs j) (hJ j))).1

end PaperI.SurfaceAssembly
