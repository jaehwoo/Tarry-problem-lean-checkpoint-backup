import CurveNet

/-! II1578–1590. Certificate arities, row sums and weight exponents
for the nine D-omitted cases. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.NVChart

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
  | L4 => 60 | Q3 => 121 | P4 => 495
  | Q3T => 205 | M5 => 216 | L5 => 200
  | R4 => 294 | Q4 => 165 | Q4S => 276

def ry : Cert → ℕ
  | L4 => 480 | Q3 => 364 | P4 => 154
  | Q3T => 281 | M5 => 151 | L5 => 141
  | R4 => 154 | Q4 => 179 | Q4S => 129

def rz : Cert → ℕ
  | L4 => 945 | Q3 => 765 | P4 => 448
  | Q3T => 680 | M5 => 839 | L5 => 1144
  | R4 => 652 | Q4 => 866 | Q4S => 719

def factor (c : Cert) (x y z : ℝ) :=
  x^495*y^495*z^495/(x^c.rx*y^c.ry*z^c.rz)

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
  | shear => 867 | shearQ => 867 | terminal => 711
  | terminalQ => 498 | mixed => 611 | mixedL => 637
  | mixedR => 533 | mixedQ => 637 | mixedSmall => 576

def a : Row → ℕ
  | shear => 0 | shearQ => 0 | terminal => 0
  | terminalQ => 284 | mixed => 0 | mixedL => 283
  | mixedR => 0 | mixedQ => 321 | mixedSmall => 219

def b : Row → ℕ
  | shear => 0 | shearQ => 229 | terminal => 0
  | terminalQ => 313 | mixed => 0 | mixedL => 0
  | mixedR => 175 | mixedQ => 266 | mixedSmall => 133

def extra (_ : Row) : ℕ := 0

def weight (r : Row) (H U W : ℝ) := W^r.extra / (H^r.n * U^r.a * W^r.b)

theorem decay (r : Row) (h : r ≠ .terminalQ) : 518 ≤ r.n := by
  cases r <;> first | decide | contradiction

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.NVChart
