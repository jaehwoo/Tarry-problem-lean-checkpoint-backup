import CurveNet

/-! II1592–1632. Certificate arities, row sums and weight exponents
for the nine D-omitted cases. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.XVChart

inductive Cert | L4 | Q3 | P4 | M5 | L5 | R4 | Q4 | Q3T | Q4S
  deriving DecidableEq, Fintype

namespace Cert

def rowId : Cert → ℕ
  | L4 => 1 | Q3 => 2 | P4 => 3
  | Q3T => 4 | M5 => 5 | L5 => 6
  | R4 => 7 | Q4 => 8 | Q4S => 9

def m : Cert → ℕ
  | L4 => 4 | Q3 => 3 | P4 => 4
  | Q3T => 3 | M5 => 5 | L5 => 5
  | R4 => 4 | Q4 => 4 | Q4S => 4

def rx : Cert → ℕ
  | L4 => 94 | Q3 => 194 | P4 => 715
  | Q3T => 306 | M5 => 121 | L5 => 295
  | R4 => 292 | Q4 => 232 | Q4S => 366

def ry : Cert → ℕ
  | L4 => 697 | Q3 => 442 | P4 => 295
  | Q3T => 403 | M5 => 309 | L5 => 211
  | R4 => 295 | Q4 => 238 | Q4S => 202

def rz : Cert → ℕ
  | L4 => 1354 | Q3 => 1011 | P4 => 310
  | Q3T => 754 | M5 => 1121 | L5 => 1639
  | R4 => 736 | Q4 => 1080 | Q4S => 817

def factor (c : Cert) (x y z : ℝ) :=
  x^715*y^715*z^715/(x^c.rx*y^c.ry*z^c.rz)

theorem arities (c : Cert) : c.m = 3 ∨ c.m = 4 ∨ c.m = 5 := by
  cases c <;> decide

end Cert

inductive Row | shear | shearQ | terminal | terminalQ | mixed | mixedL | mixedR | mixedQ | mixedSmall
  deriving DecidableEq, Fintype

namespace Row

def cert : Row → Cert
  | shear => .L4 | shearQ => .Q3 | terminal => .P4 | terminalQ => .Q3T
  | mixed => .M5 | mixedL => .L5 | mixedR => .R4 | mixedQ => .Q4 | mixedSmall => .Q4S

def n : Row → ℕ
  | shear => 1242 | shearQ => 1303 | terminal => 1227
  | terminalQ => 715 | mixed => 988 | mixedL => 912
  | mixedR => 834 | mixedQ => 951 | mixedSmall => 853

def a : Row → ℕ
  | shear => 0 | shearQ => 0 | terminal => 0
  | terminalQ => 403 | mixed => 0 | mixedL => 408
  | mixedR => 0 | mixedQ => 474 | mixedSmall => 349

def b : Row → ℕ
  | shear => 0 | shearQ => 492 | terminal => 0
  | terminalQ => 676 | mixed => 0 | mixedL => 0
  | mixedR => 390 | mixedQ => 586 | mixedSmall => 402

def extra (_ : Row) : ℕ := 0

def weight (r : Row) (H U W : ℝ) := W^r.extra / (H^r.n * U^r.a * W^r.b)

theorem decay (r : Row) (h : r ≠ .terminalQ) : 819 ≤ r.n := by
  cases r <;> first | decide | contradiction

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.XVChart
