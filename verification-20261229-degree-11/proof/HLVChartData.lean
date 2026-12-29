import CurveNet

/-! II1592–1632. Certificate arities, row sums and weight exponents
for the nine D-omitted cases. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.LVChart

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
  | L4 => 140 | Q3 => 280 | P4 => 1001
  | Q3T => 435 | M5 => 177 | L5 => 420
  | R4 => 419 | Q4 => 330 | Q4S => 514

def ry : Cert → ℕ
  | L4 => 980 | Q3 => 622 | P4 => 420
  | Q3T => 572 | M5 => 440 | L5 => 304
  | R4 => 420 | Q4 => 344 | Q4S => 293

def rz : Cert → ℕ
  | L4 => 1883 | Q3 => 1412 | P4 => 437
  | Q3T => 1047 | M5 => 1562 | L5 => 2279
  | R4 => 1020 | Q4 => 1503 | Q4S => 1141

def factor (c : Cert) (x y z : ℝ) :=
  x^1001*y^1001*z^1001/(x^c.rx*y^c.ry*z^c.rz)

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
  | shear => 1725 | shearQ => 1809 | terminal => 1708
  | terminalQ => 989 | mixed => 1373 | mixedL => 1266
  | mixedR => 1154 | mixedQ => 1319 | mixedSmall => 1186

def a : Row → ℕ
  | shear => 0 | shearQ => 0 | terminal => 0
  | terminalQ => 560 | mixed => 0 | mixedL => 569
  | mixedR => 0 | mixedQ => 662 | mixedSmall => 487

def b : Row → ℕ
  | shear => 0 | shearQ => 683 | terminal => 0
  | terminalQ => 943 | mixed => 0 | mixedL => 0
  | mixedR => 553 | mixedQ => 817 | mixedSmall => 559

def extra (_ : Row) : ℕ := 0

def weight (r : Row) (H U W : ℝ) := W^r.extra / (H^r.n * U^r.a * W^r.b)

theorem decay (r : Row) (h : r ≠ .terminalQ) : 1139 ≤ r.n := by
  cases r <;> first | decide | contradiction

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.LVChart
