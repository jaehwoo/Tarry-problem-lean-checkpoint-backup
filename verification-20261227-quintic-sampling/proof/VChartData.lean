import CurveNet

/-! Certificate arities and row sums in II1116–1122 and the nine weight
exponents of II1139–1147. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.VChart

inductive Cert | L4 | Q3 | P4 | M5 | L5 | R4 | Q4
  deriving DecidableEq, Fintype

namespace Cert

def m : Cert → ℕ
  | L4 => 4 | Q3 => 3 | P4 => 4 | M5 => 5 | L5 => 5 | R4 => 4 | Q4 => 4

def rx : Cert → ℕ
  | L4 => 4 | Q3 => 14 | P4 => 70 | M5 => 5 | L5 => 24 | R4 => 16 | Q4 => 17

def ry : Cert → ℕ
  | L4 => 64 | Q3 => 38 | P4 => 25 | M5 => 29 | L5 => 15 | R4 => 24 | Q4 => 18

def rz : Cert → ℕ
  | L4 => 142 | Q3 => 112 | P4 => 30 | M5 => 111 | L5 => 171 | R4 => 103 | Q4 => 120

def factor (c : Cert) (x y z : ℝ) :=
  x^70*y^70*z^70/(x^c.rx*y^c.ry*z^c.rz)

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
  | shear => 120 | shearQ => 132 | terminal => 112 | terminalQ => 82
  | mixed => 94 | mixedL => 89 | mixedR => 91 | mixedQ => 96 | mixedSmall => 96

def a : Row → ℕ
  | terminalQ => 50 | mixedL => 34 | mixedQ => 44 | mixedSmall => 53
  | _ => 0

def b : Row → ℕ
  | shearQ | terminalQ => 40 | mixedQ => 46 | mixedR => 4 | _ => 0

def extra : Row → ℕ
  | mixedSmall => 7 | _ => 0

def weight (r : Row) (H U W : ℝ) := W^r.extra / (H^r.n * U^r.a * W^r.b)

theorem decay (r : Row) (h : r ≠ .terminalQ) : 89 ≤ r.n := by
  cases r <;> first | decide | contradiction

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.VChart
