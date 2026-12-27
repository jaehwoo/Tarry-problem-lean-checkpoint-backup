import RQChecks
import RQGrades
import VPrinted

/-! II1173–1204. The certificate rows at S1056–1174 in the order
of the printed table. The cubic cases share one state formula. -/
noncomputable section
namespace PaperII.RChart

def printed : Model → ℕ × (Fin 3 → ℕ) × ℝ
  | .Mf => (4, ![26,114,14], 5546527766851092480)
  | .Pf => (4, ![24,70,32], 10983370863150)
  | .Cf => (4, ![17,50,56], 330176000/6561)
  | .Pa => (4, ![24,32,70], 772886014477410984630681600)
  | .Me => (4, ![26,14,114], 5546527766851092480)
  | .Le => (4, ![24,24,84], 17433922005)
  | .Ce => (3, ![23,27,107], 487/1161683025219092623645605888)
  | .Md => (4, ![16,24,103], 1150471189139816448000)
  | .Cd => (4, ![17,18,120], 310841/2821109907456)

theorem printed_table (m : Model) :
    (sampleCount m,
      (fun a : Fin 3 => ∑ i : Fin 55, (((literalRows m i).2).val a).val),
      |(minorMatrix m (modelStates m)).det|) = printed m := by
  rw [exact_table, rowExponentSums]
  cases m <;> norm_num [sampleCount, exponents, expected, expectedQ, printed]

theorem same_cubic (t : ℚ) :
    normalizedStateQ .Cf t = normalizedStateQ .Ce t ∧
    normalizedStateQ .Ce t = normalizedStateQ .Cd t := ⟨rfl, rfl⟩

theorem distinct_cubic_sums :
    exponents .Cf ≠ exponents .Ce ∧
    exponents .Cf ≠ exponents .Cd ∧
    exponents .Ce ≠ exponents .Cd := by decide +kernel

#print axioms printed_table
#print axioms same_cubic
#print axioms distinct_cubic_sums
end PaperII.RChart
