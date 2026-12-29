import HXVNetApplication
import DRoster

/-! II1592–1632. This is the mode selected by the allocation
with full-rank priority, independently of the dyadic level. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets
namespace PaperII.XVChart

variable {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 10, Family b K M r N U}

def dBranch (A : Universal G L) (ℓ : Fin 3 → ℝ) (z : Gp) (Y : CoefficientSpace 10) : Prop :=
  ∃ b : Five 10, b.1.index = 3 ∧ input (FollowLabel.diagonalState ℓ Y) z ∈ A.E (.inr b)

end PaperII.XVChart
end
