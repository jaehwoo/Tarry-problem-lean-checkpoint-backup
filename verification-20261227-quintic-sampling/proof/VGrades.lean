import VSampleData

/-! The entries of II1116–1122 in manuscript notation. -/
noncomputable section
namespace PaperII.VChart

def printed : Cert → ℕ × ℝ × (Fin 3 → ℕ)
  | .L4 => (4, 3^20/2^20, ![4,64,142])
  | .Q3 => (3, 37/(2^19*3^44), ![14,38,112])
  | .P4 => (4, 2^3*3^24*5^2*7, ![70,25,30])
  | .M5 => (5, 2^59*3^23*5, ![5,29,111])
  | .L5 => (5, 2^25*3^28, ![24,15,171])
  | .R4 => (4, 2^27*3^19*5^3*59, ![16,24,103])
  | .Q4 => (4, 163*1907/(2^16*3^16), ![17,18,120])

theorem expected_row (m : Cert) :
    (m.m, expected m, exponents m) = printed m := by
  cases m <;> norm_num [printed, expected, expectedQ, exponents, Cert.rx, Cert.ry, Cert.rz, Cert.m]

open PaperI

def multiplicities (g : Fin 55 → MonomialIndex 5) (d : Fin 5) : ℕ :=
  (Finset.univ.filter fun i => totalDegree (g i).val = d.val + 1).card

theorem input_multiplicities :
    multiplicities inputIndex = ![3,6,10,15,21] := by decide +kernel

theorem linear_multiplicities {m : Cert} (hm : m = .L4 ∨ m = .L5) :
    multiplicities (fun i => (literalRows m i).2) = ![3,6,10,15,21] := by
  rcases hm with rfl | rfl <;> decide +kernel

#print axioms expected_row
#print axioms input_multiplicities
#print axioms linear_multiplicities
end PaperII.VChart
