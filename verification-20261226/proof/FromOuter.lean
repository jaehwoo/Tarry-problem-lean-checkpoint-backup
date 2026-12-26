import FrameLevels

/-! The physical outer-frame tests give both regularity pivots on the
original frame. In particular the mixed form is read in order Z,Y. -/
noncomputable section
namespace PaperI.ThinSource
open FullParentCore

theorem regularRows_of_outer {k n : ℕ} {F : CoefficientSpace k} {g : Fin 6 → ℝ}
    {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds} {H : ℝ}
    (hn : 1 ≤ n) (hw : 0 < W.pivot) (h : CoreOuterFrame F n q Q W H g) :
    regularRows F n g := by
  have hy : frameLinearMap (originalUpperLinearMatrix g) ![0,1,0] = frameY g := by
    rw [frameLinearMap_apply]
    ext i
    fin_cases i <;> simp [originalUpperLinearMatrix,frameY,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have hz : frameLinearMap (originalUpperLinearMatrix g) ![0,0,1] = frameZ g := by
    rw [frameLinearMap_apply]
    ext i
    fin_cases i <;> simp [originalUpperLinearMatrix,frameZ,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have he : originalUpperAffineEval g 0 = frameCenter g := by
    ext i
    fin_cases i <;> simp [originalUpperAffineEval,frameCenter]
  have hx := hw.trans_le h.2.2.1
  have hm := (mul_pos hw hx).trans_le h.2.2.2.1
  rw [originalUpperCoefficientPullback_normal F g (n+1) (by omega),he] at hx
  rw [normalSecondForm_pullback _ _ hn,he,hz,hy] at hm
  exact ⟨h.1,abs_pos.mp hx,abs_pos.mp hm⟩

#print axioms regularRows_of_outer
end PaperI.ThinSource
