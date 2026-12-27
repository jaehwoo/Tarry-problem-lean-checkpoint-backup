import YControl
import YSComparison

/-! The two signs used in the grouped sum. The formula covers both
choices at the cutoff. -/
noncomputable section
open scoped Classical
namespace PaperII.YChart.Swap

def commonLevels (B H N : ℝ) (s : Bool × Bool) : ℝ :=
  (if s.1 then 1 else -1)*((if s.2 then thetaR B else thetaQ B)*H/N)

theorem level_tag (H N Q : ℝ) {B u a θ σ : ℝ}
    (ha : Branch B u a θ) (hs : σ*σ = 1) :
    ∃ signs, commonLevels B H N signs = σ*GridSign Q*(θ*H/N) := by
  have hq : GridSign Q*GridSign Q = 1 := by unfold GridSign;split <;> norm_num
  have h := sign_eq (x:=σ*GridSign Q) (by rw [mul_mul_mul_comm,hs,hq,one_mul])
  refine ⟨(decide (0 ≤ σ*GridSign Q),decide (a=0)),?_⟩
  rcases ha with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    simp [commonLevels,show (if 0 ≤ σ*GridSign Q then (1:ℝ) else -1) = σ*GridSign Q from h]

#print axioms level_tag

end PaperII.YChart.Swap

