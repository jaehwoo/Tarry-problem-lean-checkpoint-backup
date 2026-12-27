import AYWidths
import AYMeshD
import AYMeshE
import AYMeshB
import APrice
import ACentralSlice

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

def cutAxis : Regime → Fin 6
  | .mixed => 4
  | .linear | .chain => 3
  | .swapMixed | .swapCubic => 1

def Frames (m : ℕ) (P K β C G H U V W B : ℝ) (j : Fin 6) (Y : Set (CoefficientSpace 4)) :=
  ∃ levels : Fin m → ℝ, ∀ J ∈ Y, ∃ h : Tuple m,
    Window K J h ∧ Alternative 4 P (G/C) β h ∧ ‖h 0‖ ≤ B ∧
      ∀ i, Inside H U V W B (h i.succ) ∧ |h i.succ j - levels i| ≤ 1

def fullCost (H U V W : ℝ) : Regime → ℝ
  | .mixed => U*(H+U*V)*(H*(U+W)+U*V*W)*V*W*V
  | .linear | .chain => U*(H+U*V)*(H*(U+W)+U*V*W)*(H+V*W)*W
  | .swapMixed | .swapCubic => U*(H*(U+W)+U*V*W)*V*(H+V*W)*W*U

def Approx (S : Finset Gp) (x : Gp) :=
  ∃ g ∈ S, ∃ u : Gp, x = originalUpperAffineComp g u ∧ ‖u‖ ≤ 4

end PaperII.YChart

