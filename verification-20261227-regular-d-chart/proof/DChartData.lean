import CurveNet

/-! Certificate arities and row sums in II816–830 and the nine weight
exponents of II853–861. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.DChart

inductive Cert | L4 | Q3 | P4 | M5 | L5 | R4 | Q4
  deriving DecidableEq, Fintype

namespace Cert

def m : Cert → ℕ
  | L4 => 4 | Q3 => 3 | P4 => 4 | M5 => 5 | L5 => 5 | R4 => 4 | Q4 => 4

def rx : Cert → ℕ
  | L4 => 1 | Q3 => 6 | P4 => 35 | M5 => 4 | L5 => 11 | R4 => 8 | Q4 => 11

def ry : Cert → ℕ
  | L4 => 31 | Q3 => 20 | P4 => 4 | M5 => 11 | L5 => 6 | R4 => 11 | Q4 => 7

def rz : Cert → ℕ
  | L4 => 73 | Q3 => 53 | P4 => 31 | M5 => 59 | L5 => 88 | R4 => 50 | Q4 => 54

def factor (c : Cert) (x y z : ℝ) :=
  x^35*y^35*z^35/(x^c.rx*y^c.ry*z^c.rz)

theorem arities (c : Cert) : c.m = 3 ∨ c.m = 4 ∨ c.m = 5 := by
  cases c <;> decide

end Cert

inductive Row | shear | shearQ | terminal | terminalQ | mixed | mixedL | mixedR | mixedQ | mixedSmall
  deriving DecidableEq, Fintype

namespace Row

def cert : Row → Cert
  | shear => .L4 | shearQ => .Q3 | terminal => .P4 | terminalQ => .Q3
  | mixed => .M5 | mixedL => .L5 | mixedR => .R4 | mixedQ => .Q4 | mixedSmall => .Q4

def n : Row → ℕ
  | shear => 54 | shearQ => 61 | terminal => 48 | terminalQ => 38
  | mixed => 43 | mixedL => 41 | mixedR => 42 | mixedQ => 43 | mixedSmall => 43

def a : Row → ℕ
  | terminalQ => 23 | mixedL => 12 | mixedQ => 15 | mixedSmall => 24
  | _ => 0

def b : Row → ℕ
  | shearQ | terminalQ => 20 | mixedQ => 24 | _ => 0

def weight (r : Row) (H U W : ℝ) := (H^r.n * U^r.a * W^r.b)⁻¹

theorem decay (r : Row) : 38 ≤ r.n := by
  cases r <;> decide

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.DChart
