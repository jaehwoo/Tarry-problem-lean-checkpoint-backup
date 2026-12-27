import CurveNet

/-! Certificate arities and row sums in II1315–1321 and the nine weight
exponents of II1347–1355. In the last row the first band is the product uw. -/
noncomputable section
namespace PaperII.SVChart

inductive Cert | L4 | Q3 | P4 | M5 | L5 | R4 | Q4
  deriving DecidableEq, Fintype

namespace Cert

def m : Cert → ℕ
  | L4 => 4 | Q3 => 3 | P4 => 4 | M5 => 5 | L5 => 5 | R4 => 4 | Q4 => 4

def rx : Cert → ℕ
  | L4 => 10 | Q3 => 27 | P4 => 126 | M5 => 17 | L5 => 46 | R4 => 31 | Q4 => 35

def ry : Cert → ℕ
  | L4 => 118 | Q3 => 73 | P4 => 46 | M5 => 48 | L5 => 30 | R4 => 46 | Q4 => 35

def rz : Cert → ℕ
  | L4 => 250 | Q3 => 192 | P4 => 55 | M5 => 204 | L5 => 302 | R4 => 181 | Q4 => 205

def factor (c : Cert) (x y z : ℝ) :=
  x^126*y^126*z^126/(x^c.rx*y^c.ry*z^c.rz)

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
  | shear => 222 | shearQ => 239 | terminal => 213 | terminalQ => 146
  | mixed => 175 | mixedL => 164 | mixedR => 166 | mixedQ => 173 | mixedSmall => 173

def a : Row → ℕ
  | terminalQ => 93 | mixedL => 68 | mixedQ => 82 | mixedSmall => 91
  | _ => 0

def b : Row → ℕ
  | shearQ | terminalQ => 80 | mixedQ => 94 | mixedR => 16 | mixedSmall => 3 | _ => 0

def extra (_ : Row) : ℕ := 0

def weight (r : Row) (H U W : ℝ) := W^r.extra / (H^r.n * U^r.a * W^r.b)

theorem decay (r : Row) (h : r ≠ .terminalQ) : 164 ≤ r.n := by
  cases r <;> first | decide | contradiction

end Row

#print axioms Cert.arities
#print axioms Row.decay
end PaperII.SVChart
