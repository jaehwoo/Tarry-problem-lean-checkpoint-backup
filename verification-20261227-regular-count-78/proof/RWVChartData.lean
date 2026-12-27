import CurveNet

/-! Certificate arities and row sums in II1514–1522 and the nine weight
exponents of II1459–1461. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.WVChart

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
  | L4 => 36 | Q3 => 82 | P4 => 330
  | Q3T => 135 | M5 => 51 | L5 => 130
  | R4 => 129 | Q4 => 95 | Q4S => 168

def ry : Cert → ℕ
  | L4 => 318 | Q3 => 201 | P4 => 130
  | Q3T => 180 | M5 => 136 | L5 => 90
  | R4 => 130 | Q4 => 109 | Q4S => 86

def rz : Cert → ℕ
  | L4 => 636 | Q3 => 472 | P4 => 142
  | Q3T => 356 | M5 => 524 | L5 => 770
  | R4 => 346 | Q4 => 511 | Q4S => 375

def factor (c : Cert) (x y z : ℝ) :=
  x^330*y^330*z^330/(x^c.rx*y^c.ry*z^c.rz)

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
  | shear => 582 | shearQ => 613 | terminal => 570
  | terminalQ => 339 | mixed => 461 | mixedL => 428
  | mixedR => 392 | mixedQ => 447 | mixedSmall => 397

def a : Row → ℕ
  | shear => 0 | shearQ => 0 | terminal => 0
  | terminalQ => 189 | mixed => 0 | mixedL => 188
  | mixedR => 0 | mixedQ => 226 | mixedSmall => 162

def b : Row → ℕ
  | shear => 0 | shearQ => 229 | terminal => 0
  | terminalQ => 313 | mixed => 0 | mixedL => 0
  | mixedR => 175 | mixedQ => 266 | mixedSmall => 190

def extra (_ : Row) : ℕ := 0

def weight (r : Row) (H U W : ℝ) := W^r.extra / (H^r.n * U^r.a * W^r.b)

theorem decay (r : Row) (h : r ≠ .terminalQ) : 382 ≤ r.n := by
  cases r <;> first | decide | contradiction

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.WVChart
