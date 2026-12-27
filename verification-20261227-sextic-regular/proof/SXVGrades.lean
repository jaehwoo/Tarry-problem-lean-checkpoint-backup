import SXVSampleData

/-! The entries of II1315–1321 in manuscript notation. -/
noncomputable section
namespace PaperII.SVChart

def printed : Cert → ℕ × ℝ × (Fin 3 → ℕ)
  | .L4 => (4, 3^40/2^36, ![10,118,250])
  | .Q3 => (3, 11/(2^29*3^82), ![27,73,192])
  | .P4 => (4, 2^3*3^38*5^2*7*11, ![126,46,55])
  | .M5 => (5, 2^93*3^39*5, ![17,48,204])
  | .L5 => (5, 2^43*3^48, ![46,30,302])
  | .R4 => (4, 2^46*3^38*5^4, ![31,46,181])
  | .Q4 => (4, 7*53*101/(2^33*3^24), ![35,35,205])

theorem expected_row (m : Cert) :
    (m.m, expected m, exponents m) = printed m := by
  cases m <;> norm_num [printed, expected, expectedQ, exponents, Cert.rx, Cert.ry, Cert.rz, Cert.m]

open PaperI

def multiplicities (g : Fin 83 → MonomialIndex 6) (d : Fin 6) : ℕ :=
  (Finset.univ.filter fun i => totalDegree (g i).val = d.val + 1).card

theorem input_multiplicities :
    multiplicities inputIndex = ![3,6,10,15,21,28] := by decide +kernel

theorem linear_multiplicities {m : Cert} (hm : m = .L4 ∨ m = .L5) :
    multiplicities (fun i => (literalRows m i).2) = ![3,6,10,15,21,28] := by
  rcases hm with rfl | rfl <;> decide +kernel

#print axioms expected_row
#print axioms input_multiplicities
#print axioms linear_multiplicities
end PaperII.SVChart
