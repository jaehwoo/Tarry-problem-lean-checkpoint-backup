import FVolume
import FOrdered

/-! I1589–1593, II952–973. The box is in the original upper group.
The fifth coordinate is the y translation and uses the larger of H and UW. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

def Box (H U W B q : ℝ) (x : Gp) :=
  let M := max H (U*W)
  |x 0| ≤ B*H ∧ |x 1| ≤ B*(H*U) ∧ |x 2| ≤ B*(H*M) ∧
    |x 3| ≤ B*U ∧ |x 4| ≤ B*M ∧ |x 5| ≤ B*W ∧ x 0 = q

def Frames (m : ℕ) (P K β C G H U W B : ℝ) (Y : Set (CoefficientSpace 4)) :=
  ∃ levels : Fin m → ℝ, ∀ J ∈ Y, ∃ (l : Gp) (h : Tuple m),
    Window K J h ∧ Alternative 4 P (G/C) β h ∧ ‖l‖ ≤ B ∧ ‖h 0‖ ≤ B ∧
      ∀ i, ∃ x y, Box H U W B (levels i) x ∧ ‖y‖ ≤ B ∧
        h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y

def Weight (H U W : ℝ) (large : Bool) :=
  (if large then H^29*U^43*W^27 else H^66)⁻¹ *
    (H^2*U^2*W*(max H (U*W))^2)^(if large then 2 else 3 : ℕ)

end PaperII.AChart
