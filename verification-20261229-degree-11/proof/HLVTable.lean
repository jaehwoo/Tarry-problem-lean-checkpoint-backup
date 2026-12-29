import HLCore
import HLVNormalize

/-! II1592–1632. The degree-eleven D chart uses the nine supplied row
sets, retaining the actual time indices. -/
noncomputable section
namespace PaperII.LVChart

theorem actual_matrix (m : Model) :
    minorMatrix m (modelStates m) = Finite11.sampleMatrix m.rowId (Finite78.modelR m.rowId) := by
  funext i j
  rfl

theorem exact_determinant (m : Model) :
    (minorMatrix m (modelStates m)).det =
      (Finite11.sampleMatrix m.rowId (Finite78.modelR m.rowId)).det := by
  rw [actual_matrix]

theorem exact_expected (m : Model) :
    expected m = |((Finite11.rationalMinor m.rowId).det : ℝ)| :=
  congrArg (fun x : ℝ => |x|) ((exact_determinant m).trans (Finite11.det_cast _).symm)

theorem exact_table (certs : ∀ i, 1 ≤ i ∧ i ≤ 22 → Finite11.CompleteMinor i) : Table := by
  intro m
  have h := (certs _ (rowId_bounds m)).nonsingular
  exact abs_pos.mpr (fun hz => h ((exact_determinant m).symm.trans hz))

#print axioms actual_matrix
#print axioms exact_determinant
#print axioms exact_expected
#print axioms exact_table
end PaperII.LVChart
end
