import DSlotVelocity
import DAllJets
import DSpacedRates

/-! Read only the original six rates and the three mixed expressions
at an ordinary parameter of the same allocated sheet. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.DChart

def Row.gauged : Row → Bool
  | .shear | .shearQ | .terminal | .terminalQ => false
  | _ => true

def selectField (r : Row) (d : ℝ) (a : Gp) (v : Fin 3 → ℝ) : Gp :=
  if r.gauged then ![d*v 0,0,d*v 2,d,0,d*v 1] else d • a

def InitialBox (C H u w : ℝ) (a : Gp) : Prop :=
  2*|a 0| ≤ C*max 1 u ∧ 2*|a 1| ≤ C*H ∧ 2*|a 2| ≤ C*H ∧
  2*|a 3| ≤ C*H ∧ 2*|a 4| ≤ C*H ∧ 2*|a 5| ≤ C*max 1 w

def InitialGauge (r : Row) (C : ℝ) (a : Gp) : Prop :=
  r.gauged = true → 2*|a 1| ≤ C ∧ 2*|a 4| ≤ C

variable {K M : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 4)

def extrasAt (y : ℝ) (i : Fin 3) : ℝ := (A.F j).val h x (mixed 4 i) y

def ratePrime (y : ℝ) (i : Fin 6) : ℝ :=
  (A.F j).val h x (jet (observed (.inl i)) 1) y

theorem mixed_at {y : ℝ} (hn : slotRate A j h x y 3 = 1) (r : Row) (d : ℝ) :
    let a := slotRate A j h x y
    let p := ratePrime A j h x y
    movedRate (d • a) (if r.gauged then a 1 else 0) (if r.gauged then a 4 else 0)
      (if r.gauged then d*p 1 else 0) (if r.gauged then d*p 4 else 0) =
        selectField r d a (extrasAt A j h x y) := by
  intro a p
  unfold selectField
  by_cases hg : r.gauged = true
  · simp only [if_pos hg]
    exact mixed_rates_spaced hn d (p 1) (p 4)
  · simp only [if_neg hg,movedRate_zero_gauge]

#print axioms mixed_at
end PaperII.DChart
