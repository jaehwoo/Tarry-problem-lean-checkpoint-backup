import PaperILean.Nov18NullChartFamily

noncomputable section
namespace PaperI.SurfaceAssembly
open Set MeasureTheory CommonNullAssignment BoundedCharacteristic
open scoped ENNReal BigOperators

namespace NullChartAssignment
variable {k : ℕ} {ι : Type} [DecidableEq ι] {C : NullChartFormat k} {P : ℝ}
    {fixed : ι→Fin 6→ℝ} {X : NullChartInput C ι P fixed} (Y : NullChartAssignment X)

/-- Exact source-tag membership at an arbitrary pair of real lengths. -/
def phasesAtLengths (source : Set C.parameters) (i : ι) (L W : ℝ) : Set (CoefficientSpace k) :=
  {J | ∃ p∈source, ∃ j : Fin Y.run.bands.count, p ∘ Sum.inl=J ∧ i∈Y.run.piece p j ∧
    Y.run.tag j p=(L,W) ∧ True}

theorem phasesAtLengths_scale (source : Set C.parameters) (i : ι) (A : NullScale) :
    Y.phasesAtLengths source i A.L A.W=Y.phases source i A := rfl

theorem exists_scale_of_mem {source : Set C.parameters} {i : ι} {L W : ℝ}
    {J : CoefficientSpace k} (h : J∈Y.phasesAtLengths source i L W) :
    ∃ A : NullScale, A.L=L ∧ A.W=W := by
  obtain ⟨p,_,j,_,hi,ht,_⟩ := h
  obtain ⟨R⟩ := Y.run.certificate p j ⟨i,hi⟩
  exact ⟨R.scale,Prod.mk.inj (R.tag_eq.trans ht)⟩

end NullChartAssignment

theorem original_null_chart_family_at_lengths {k : ℕ} {ι γ : Type} [DecidableEq ι] [Fintype γ]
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
        ∀ (source : ∀ j, Set (C j).parameters) (i : ι) (L W : ℝ),
        (∀ j, ∀ p∈source j,(X j).sheet p) →
        (∀ j, ∀ J∈(Y j).phasesAtLengths (source j) i L W,(X j).pointBounds J i) →
        volume (⋃ j,(Y j).phasesAtLengths (source j) i L W)≤
          ENNReal.ofReal (P^loss*(L*W)^(-((chi k:ℝ)+4))) := by
  classical
  obtain ⟨d,c,h⟩ := original_null_chart_family (ι:=ι) hk C hDD hCover hCells hPath hHardt hPlain hQE hQuant hNash hPiece
  refine ⟨d,c,?_⟩
  intro P hP fixed X hδ
  obtain ⟨Y,hY⟩ := h hP fixed X hδ
  refine ⟨Y,?_⟩
  intro source i L W hs hPt
  by_cases hne : (⋃ j,(Y j).phasesAtLengths (source j) i L W).Nonempty
  · obtain ⟨J,hJ⟩ := hne
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hJ
    obtain ⟨A,rfl,rfl⟩ := (Y j).exists_scale_of_mem hj
    exact hY source i A hs hPt
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]
    exact zero_le _

end PaperI.SurfaceAssembly
