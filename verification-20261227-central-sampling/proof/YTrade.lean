import YThreshold
import YFullGain
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
open PaperI.OriginalSamplingComparisons

open PaperII.AChart
variable {B H W u a θ : ℝ} {m : Model}

/-- The two determinant gains have a common lower price on their
respective ranges, including the shared endpoint. -/
theorem common_gain (hh : 1 ≤ H) (hw : 1 ≤ W) (hB : 8 ≤ B)
    (ha : Branch B (u*W) a θ) (hm : Kind m a) :
    H^51*W^9 ≤ m.gain H u 1 W := by
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact le_rfl
  rcases ha with ⟨_,_,hx⟩|⟨he,_⟩
  · have ht : 1 ≤ u*W := (show 1 ≤ B^27 from one_le_pow₀ (by linarith)).trans hx
    calc
      _ ≤ H^51*W^9*(H*(u*W)^24) := le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ ht))
      _ = _ := by rw [Model.gain]; ring
  norm_num at he

theorem absorb_cost {G : ℝ} (hB : 8 ≤ B) (hg : 0 ≤ G) :
    G/B^12000 * B^273 * 2^42 * (B^60)^190 ≤ G := by
  have h : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  calc
    _ ≤ G/B^12000 * B^273 * B^42 * (B^60)^190 := by gcongr; linarith
    _ = G/B^12000 * B^(273+42+60*190) := by
      simp only [← pow_mul, pow_add, mul_assoc]
    _ ≤ G/B^12000 * B^12000 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h (by decide)) (by positivity)
    _ = G := div_mul_cancel₀ _ (by positivity)

#print axioms common_gain
#print axioms absorb_cost
end PaperII.YChart.Swap
