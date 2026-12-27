import FGeometry
import TFrame
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

def Valid (B : ℝ) (p : RefRates) :=
  |p.a| ≤ B ∧ |p.c| ≤ B ∧ |p.d| ≤ B ∧ (1 ≤ B * |p.a| ∨ 1 ≤ B * |p.c|)

def pick (H B : ℝ) (p : RefRates) :=
  selectBranch H B (B^9) (B^20) (p.U H) (p.v H) (p.r H)
end PaperII.FChart

