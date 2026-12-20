import ThinNullVolume
import ThinNullReadout

/-! I1200–1217, I2974–2982. Uniform physical-fiber allocation for the
null branch and its fixed-key tail in normalized coefficient space. -/
noncomputable section
namespace PaperI.SurfaceAssembly
open Set MeasureTheory CommonNullAssignment BoundedCharacteristic Incidence
open scoped ENNReal

theorem fiber_null_assignment {k : ℕ} (hk : 10≤k) (C : NullChartFormat k)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCover : PublishedFiniteConnectedCover) (hCells : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hQuant : PublishedQuantitativeRealQE) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ defect loss z : ℕ, ∀ {P : ℝ}, 2≤P →
    ∀ (R₀ : PhysicalFiber (NullScalarParameters k C.σ)) (fixed : ℕ → Fin 6 → ℝ)
      (X : NullChartInput (C.atFiber hQE R₀) ℕ P fixed), X.δ≤(P^defect)⁻¹ →
    ∀ (labels : Finset ℕ) (params : CoefficientSpace k → C.parameters),
      (∀ J, (params J) ∘ Sum.inl = J) →
    ∃ A : ThinAssignment k labels
        (P^z*(1+Real.log (P^(C.physPow+C.qPow+5)*X.d₁⁻¹))^z) (P^z*X.Λ),
      (∀ J (j : ↥labels), X.sheet (params J) → X.pointBounds J j.val →
        j.val ∈ (X.rq.model X.localScale.P_ge X.core).active (params J) →
        ∃ u ∈ A.pieces J, j ∈ u.2) ∧
      ∀ j L W, 1 ≤ W → W ≤ L → coefficientMeasure k (A.event fixed j L W) ≤
        ENNReal.ofReal (P^loss*(L*W)^(-((chi k:ℝ)+4))) := by
  obtain ⟨d,l,z,h⟩ := fiber_null_chart (ι:=ℕ) hk C hDD hCover hCells hPath hHardt
    hPlain hQE hQuant hNash hPiece
  refine ⟨d,l,z,?_⟩
  intro P hP R₀ fixed X hδ labels params hparams
  obtain ⟨Y,hz,hvol⟩ := h hP R₀ fixed X hδ
  subst z
  obtain ⟨A,hcov,he⟩ := null_chart_readout X Y labels params hparams
  refine ⟨A,hcov,?_⟩
  intro j L W _ _
  let source := params '' {J | X.sheet (params J) ∧ X.pointBounds J j.val}
  change volume (A.event fixed j L W) ≤ _
  apply le_trans (measure_mono (he j L W))
  rw [WideRibbon.original_upper_pullback_volume]
  rcases (Y.phasesAtLengths source j.val L W).eq_empty_or_nonempty with hh | ⟨J,hJ⟩
  · change volume (Y.phasesAtLengths source j.val L W) ≤ _
    rw [hh,measure_empty]
    exact bot_le
  obtain ⟨a,rfl,rfl⟩ := Y.exists_scale_of_mem hJ
  apply hvol source j.val a
  · rintro _ ⟨K,hK,rfl⟩
    exact hK.1
  · rintro J' ⟨_,⟨K,hK,rfl⟩,_,heq,_⟩
    rw [← heq,hparams]
    exact hK.2

#print axioms fiber_null_assignment
end PaperI.SurfaceAssembly
