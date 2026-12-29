import HLVNetApplication
import DRoster

/-! II1592–1632. This is the mode selected by the allocation
with full-rank priority, independently of the dyadic level. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets
namespace PaperII.LVChart

variable {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 11, Family b K M r N U}

def dBranch (A : Universal G L) (ℓ : Fin 3 → ℝ) (z : Gp) (Y : CoefficientSpace 11) : Prop :=
  ∃ b : Five 11, b.1.index = 3 ∧ input (FollowLabel.diagonalState ℓ Y) z ∈ A.E (.inr b)

end PaperII.LVChart
end
