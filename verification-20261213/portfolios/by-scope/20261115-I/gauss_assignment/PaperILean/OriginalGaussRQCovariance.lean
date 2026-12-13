import PaperILean.OriginalGaussRQOrbit

/-! The scalar physical tests survive translation from the normalized root
continuation to the literal original lifted branch. -/
noncomputable section
namespace PaperI
open Set Filter Metric
open scoped Topology Matrix

theorem gauss_actual_root_pivots_transport {k n : ℕ} (F : CoefficientSpace k)
    (hn : 1 ≤ n) (g : Fin 6 → ℝ) (a w : OriginalGaussPlane)
    (hzero : originalGaussParameterEquations (originalUpperCoefficientPullback F g) n (a,w) = 0)
    (hκ : gaussRootNormalPivot (originalUpperCoefficientPullback F g) n a w ≠ 0) :
    let a' := originalGaussParameterTranslate g a
    let w' := originalGaussRootTransport g a w
    let J := originalUpperCoefficientPullback F g
    gaussRootNormalPivot F n a' w' = gaussRootNormalPivot J n a w ∧
      gaussRootFirstCurvature F n a' w' = gaussRootFirstCurvature J n a w ∧
      gaussRootHessianDet F n a' w' = gaussRootHessianDet J n a w := by
  intro a' w' J
  have hE : originalGaussParameterEquations F n (a',w') = 0 := by
    rw [originalGauss_equations_fixed_frame F hn] at hzero
    exact hzero
  have hK : gaussRootNormalPivot F n a' w' = gaussRootNormalPivot J n a w := by
    change originalNormalPhase F (n+1) (originalUpperAffineEval g (gaussRootPhysicalPoint a w)) = _
    exact (originalUpperCoefficientPullback_normal F g (n+1) (by omega) _).symm
  have hK' : gaussRootNormalPivot F n a' w' ≠ 0 := hK.symm ▸ hκ
  let X := gaussRootPhysicalPoint a' w'
  let v : OriginalGaussPlane := ![w' 1,a' 1]
  let t : OriginalGaussPlane := ![w 1,a 1]
  let G := originalNormalPhase F n
  have hG0 : G X = 0 := by
    rw [originalGaussParameterEquations_apply] at hE
    exact congrFun hE 0
  have hG : ContDiffAt ℝ 2 G X := (originalNormalPhase_contDiff F n _).contDiffAt
  have hDx : fderiv ℝ G X ![1,0,0] ≠ 0 := by
    change fderiv ℝ (originalNormalPhase F n) X ![1,0,0] ≠ 0
    rw [originalNormalPhase_dx]
    exact hK'
  obtain ⟨c,hc₀,hc,hroot,_⟩ := originalNormal_local_graph_of_order G (w' 0) v 2
    (by norm_num) hG hG0 hDx
  have hbase : originalGaussGraphBaseChange g t = v := rfl
  let b := originalGaussGraphPullback g c
  have hb : ContDiffAt ℝ 2 b t := originalGaussGraphPullback_contDiffAt g c t 2 (hbase.symm ▸ hc)
  have hb₀ : b t = w 0 := by
    simp only [b,originalGaussGraphPullback,hbase,hc₀]
    change w 0 + g 0 * w 1 + g 1 * a 1 + g 2 - g 0 * w 1 - g 1 * a 1 - g 2 = w 0
    ring
  have hbroot : ∀ᶠ u in 𝓝 t, originalNormalPhase J n (originalNormalLift b u) = 0 :=
    originalUpperCoefficientPullback_graph_root_germ F g n hn c t (hbase.symm ▸ hroot)
  have hr := originalGaussGraphPullback_R c g t (hbase.symm ▸ hc)
  have hΔ := gauss_graphPullback_hessian_det c g t (hbase.symm ▸ hc)
  refine ⟨hK,?_,?_⟩
  · rw [gaussRootFirstCurvature_eq F a' w' c hc₀ hc hroot hK',
      gaussRootFirstCurvature_eq J a w b hb₀ hb hbroot hκ]
    simpa only [hbase] using hr.symm
  · rw [gaussRootHessianDet_eq F a' w' c hc₀ hc hroot hK',
      gaussRootHessianDet_eq J a w b hb₀ hb hbroot hκ]
    simpa only [hbase] using hΔ.symm

end PaperI
