import DFrozenModels

/-! II837–861. Signed diagonal references at a single sample.
Only principal rates enter the conditioning estimate. The residual
conditions measure all other active rates in these same coordinates. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def referenceScale (c : Cert) (v : Gp) : Fin 3 → ℝ :=
  match c with
  | .L4 | .L5 => ![v 0*v 3,v 3,1]
  | .Q3 | .Q4 => ![v 0*(v 3*v 5),v 3*v 5,v 5]
  | .P4 => ![1,v 3*v 5,v 5]
  | .M5 => ![v 2,v 3,1]
  | .R4 => ![v 2,v 3*v 5,v 5]

def Residual (c : Cert) (ε : ℝ) (v : Gp) : Prop :=
  match c with
  | .L4 | .L5 => |v 1| ≤ ε*|v 0*v 3|
  | .Q3 | .Q4 => |v 1| ≤ ε*|v 0*v 3| ∧ |v 2| ≤ ε*|v 0*(v 3*v 5)| ∧
      |v 4| ≤ ε*|v 3*v 5|
  | .P4 => |v 4| ≤ ε*|v 3*v 5|
  | .M5 => |v 0*v 3| ≤ ε*|v 2| ∧ v 1 = 0 ∧ v 4 = 0 ∧ |v 5| ≤ ε
  | .R4 => |v 0*(v 3*v 5)| ≤ ε*|v 2| ∧ v 1 = 0 ∧ v 4 = 0

theorem residual_close {c : Cert} {ε : ℝ} {v : Gp} (he : 0 ≤ ε) (hr : Residual c ε v) :
    RawClose c ε (referenceScale c v) v := by
  have self (i : Fin 6) : |v i - v i| ≤ ε*|v i| := by
    rw [sub_self,abs_zero]
    exact mul_nonneg he (abs_nonneg _)
  cases c
  · exact raw_L (Or.inl rfl) (self 0) hr (self 3)
  · exact raw_Q (Or.inl rfl) (self 0) hr.1 hr.2.1 (self 3) hr.2.2 (self 5)
  · exact raw_P he (self 3) hr (self 5)
  · exact raw_M he hr.1 hr.2.1 (self 2) (self 3) hr.2.2.1 hr.2.2.2
  · exact raw_L (Or.inr rfl) (self 0) hr (self 3)
  · exact raw_R he hr.1 hr.2.1 (self 2) (self 3) hr.2.2 (self 5)
  · exact raw_Q (Or.inr rfl) (self 0) hr.1 hr.2.1 (self 3) hr.2.2 (self 5)

/-- Denominators of the principal rates. In the small-u cubic branch
the first denominator is u itself, even though its original width is one. -/
def referenceUnit (r : Row) (H u w : ℝ) : Gp :=
  match r with
  | .shear | .shearQ => ![H,0,H,H,0,max 1 w]
  | .terminal => ![max 1 u,0,H,H,0,H]
  | .mixedR => ![max 1 u,0,H,H,0,w]
  | .mixedQ | .mixedSmall => ![u,0,H,H,0,w]
  | .terminalQ | .mixed | .mixedL => ![max 1 u,0,H,H,0,max 1 w]

def PrincipalSize (c : Cert) (P B : ℝ) (v : Gp) : Prop :=
  let ok := TwoSidedPowerBound P B
  match c with
  | .L4 | .L5 => ok (v 0) ∧ ok (v 3)
  | .Q3 | .Q4 => ok (v 0) ∧ ok (v 3) ∧ ok (v 5)
  | .P4 => ok (v 3) ∧ ok (v 5)
  | .M5 => ok (v 2) ∧ ok (v 3)
  | .R4 => ok (v 2) ∧ ok (v 3) ∧ ok (v 5)

def ReferenceSize (r : Row) (P B H u w : ℝ) (v : Gp) : Prop :=
  PrincipalSize r.cert P B (v / referenceUnit r H u w)

theorem reference_unit {r : Row} {H u w C : ℝ} (hr : r.regime C H u w) :
    coarse r H (r.band u w) (max 1 w) = referenceScale r.cert (referenceUnit r H u w) := by
  cases r <;> simp only [Row.regime] at hr
  case' mixedR => rw [max_eq_right hr.1]
  case' mixedQ => simp only [Row.band,max_eq_right hr.1,max_eq_right hr.2]
  case' mixedSmall => rw [max_eq_right hr.2.1]
  all_goals
    ext i
    fin_cases i <;>
      simp [referenceUnit,referenceScale,Row.cert,coarse,Row.sx,Row.sy,Row.sz,Row.band] <;> ring

theorem reference_div (c : Cert) (v p : Gp) (i : Fin 3) :
    referenceScale c v i / referenceScale c p i = referenceScale c (v/p) i := by
  cases c <;> fin_cases i <;> simp [referenceScale,div_eq_mul_inv,mul_inv] <;> ring

theorem principal_size {c : Cert} {P B : ℝ} {v : Gp} (hP : 2 ≤ P) (hB : 0 ≤ B)
    (hs : PrincipalSize c P B v) (i : Fin 3) :
    TwoSidedPowerBound P (B+B+B) (referenceScale c v i) := by
  have hp : 1 ≤ P := one_le_two.trans hP
  have hp' := zero_lt_one.trans_le hp
  let ok := TwoSidedPowerBound P B
  let goal := TwoSidedPowerBound P (B+B+B)
  have single {x : ℝ} (h : ok x) : goal x :=
    TwoSidedPowerBound.mono h hp (by linarith only [hB])
  have pair {x y : ℝ} (h : ok x) (k : ok y) : goal (x*y) :=
    (TwoSidedPowerBound.mul hp' h k).mono hp (by linarith only [hB])
  have triple {x y z : ℝ} (h : ok x) (k : ok y) (l : ok z) : goal (x*(y*z)) := by
    rw [← mul_assoc]
    exact (TwoSidedPowerBound.mul hp' h k).mul hp' l
  have unit : goal 1 := single ((TwoSidedPowerBound.one P).mono hp hB)
  cases c <;> simp only [PrincipalSize] at hs
  · fin_cases i
    · exact pair hs.1 hs.2
    · exact single hs.2
    · exact unit
  · fin_cases i
    · exact triple hs.1 hs.2.1 hs.2.2
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2
  · fin_cases i
    · exact unit
    · exact pair hs.1 hs.2
    · exact single hs.2
  · fin_cases i
    · exact single hs.1
    · exact single hs.2
    · exact unit
  · fin_cases i
    · exact pair hs.1 hs.2
    · exact single hs.2
    · exact unit
  · fin_cases i
    · exact single hs.1
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2
  · fin_cases i
    · exact triple hs.1 hs.2.1 hs.2.2
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2

theorem reference_size {r : Row} {P B H u w C : ℝ} {v : Gp} (hP : 2 ≤ P) (hB : 0 ≤ B)
    (hreg : r.regime C H u w) (hs : ReferenceSize r P B H u w v) :
    ∀ i, TwoSidedPowerBound P (B+B+B)
      (referenceScale r.cert v i / coarse r H (r.band u w) (max 1 w) i) := by
  intro i
  rw [reference_unit hreg,reference_div]
  exact principal_size hP hB hs i

#print axioms residual_close
#print axioms reference_unit
#print axioms reference_div
#print axioms principal_size
#print axioms reference_size
end PaperII.DChart
