import CurveNet

/-! Certificate arities and row sums in II1514–1522 and the nine weight
exponents of II1459–1461. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.UVChart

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
  | L4 => 20 | Q3 => 51 | P4 => 210
  | Q3T => 81 | M5 => 32 | L5 => 80
  | R4 => 82 | Q4 => 64 | Q4S => 97

def ry : Cert → ℕ
  | L4 => 200 | Q3 => 123 | P4 => 80
  | Q3T => 116 | M5 => 84 | L5 => 54
  | R4 => 80 | Q4 => 62 | Q4S => 52

def rz : Cert → ℕ
  | L4 => 410 | Q3 => 305 | P4 => 91
  | Q3T => 228 | M5 => 336 | L5 => 496
  | R4 => 220 | Q4 => 318 | Q4S => 255

def factor (c : Cert) (x y z : ℝ) :=
  x^210*y^210*z^210/(x^c.rx*y^c.ry*z^c.rz)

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
  | shear => 372 | shearQ => 393 | terminal => 361
  | terminalQ => 217 | mixed => 292 | mixedL => 274
  | mixedR => 249 | mixedQ => 285 | mixedSmall => 262

def a : Row → ℕ
  | shear => 0 | shearQ => 0 | terminal => 0
  | terminalQ => 123 | mixed => 0 | mixedL => 118
  | mixedR => 0 | mixedQ => 137 | mixedSmall => 113

def b : Row → ℕ
  | shear => 0 | shearQ => 145 | terminal => 0
  | terminalQ => 199 | mixed => 0 | mixedL => 0
  | mixedR => 111 | mixedQ => 177 | mixedSmall => 104

def extra (_ : Row) : ℕ := 0

def weight (r : Row) (H U W : ℝ) := W^r.extra / (H^r.n * U^r.a * W^r.b)

theorem decay (r : Row) (h : r ≠ .terminalQ) : 243 ≤ r.n := by
  cases r <;> first | decide | contradiction

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.UVChart
