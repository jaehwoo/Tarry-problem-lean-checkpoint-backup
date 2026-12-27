import SXDistinct
import SXChecks
import SXGrades
import SXVPrinted

/-! II1322–1337. The certificate rows at S1264–1361 in the order
of the printed table. The cubic cases share one state formula. -/
noncomputable section
namespace PaperII.SRChart

def printed : Model → ℕ × (Fin 3 → ℕ) × ℝ
  | .Mf => (4, ![50,202,27], 2^60*3^26*5)
  | .Pf => (4, ![46,126,55], 2^3*3^38*5^2*7*11)
  | .Cf => (4, ![34,89,96], 2^15*5^3*7*11*13/3^24)
  | .Pa => (4, ![46,55,126], 2^83*3^38*5^2*7*11)
  | .Me => (4, ![50,27,202], 2^60*3^26*5)
  | .Le => (4, ![46,46,143], 2*3^41)
  | .Ce => (3, ![46,49,183], 11*23*241/(2^37*3^75))
  | .Md => (4, ![30,47,181], 2^46*3^37*5^4)
  | .Cd => (4, ![35,35,205], 7*53*101/(2^33*3^24))

theorem printed_table (m : Model) :
    (sampleCount m,
      (fun a : Fin 3 => ∑ i : Fin 83, (((literalRows m i).2).val a).val),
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
end PaperII.SRChart
