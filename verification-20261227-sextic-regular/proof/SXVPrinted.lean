import SXVChecks
import SXVGrades

/-! The entries of II1315–1321 in manuscript notation. -/
noncomputable section
namespace PaperII.SVChart

open PaperI

/-- Consecutive input columns are ordered by total degree, then by x, y, z. -/
theorem input_order : ∀ i : Fin 82,
    let a := (inputIndex i.castSucc).val
    let b := (inputIndex i.succ).val
    totalDegree a < totalDegree b ∨
      totalDegree a = totalDegree b ∧ (a 0 < b 0 ∨
        a 0 = b 0 ∧ (a 1 < b 1 ∨ a 1 = b 1 ∧ a 2 < b 2)) := by
  decide +kernel

theorem printed_table (m : Cert) :
    (m.m, |(minorMatrix m (modelStates m)).det|,
      (fun a : Fin 3 => ∑ i : Fin 83, (((literalRows m i).2).val a).val)) =
        printed m := by
  rw [exact_table, rowExponentSums]
  exact expected_row m

#print axioms input_order
#print axioms printed_table
end PaperII.SVChart
