import YGram
import YDetIdentity

/-! II1039. Extract a minor of the original sample map after the two-sided
comparison. This form of the conclusion is suitable for the original nets. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
open PaperI.OriginalSamplingComparisons
open PaperII.AChart
open PaperII.DChart (inputEquiv)
attribute [local irreducible] inputEquiv literalRows modelStatesQ

theorem polynomial_loss (C : ℝ) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ B : ℝ, d ≤ B → loss Index (C*(6*B)^8) ≤ B^273 := by
  have hc : Fintype.card Index = 34 := (Fintype.card_congr inputEquiv).symm.trans (Fintype.card_fin _)
  let t := (Fintype.card (Index → Index) : ℝ)*(C*6^8)^34
  refine ⟨max 1 t,le_max_left _ _,?_⟩
  intro B hB
  have h := (le_max_right _ _).trans hB
  calc
    _ = t*B^272 := by
      unfold loss
      rw [hc,mul_pow (6:ℝ),← mul_assoc C,mul_pow,← pow_mul,← mul_assoc]
    _ ≤ B*B^272 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ]

attribute [local irreducible] loss
theorem transported :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ (m : Model) (g : Fin m.m → Gp) (r₀ : ℝ) (r : Fin m.m → ℝ)
    {B Δ : ℝ}, d ≤ B → (∀ i, |r i| ≤ B) →
      Δ * B^273 ≤ |(swappedMinor m g r₀ r).det| →
      ∃ s, Δ ≤ |LinearMap.det (sampleMinor 4 m.m g s)| := by
  obtain ⟨C,_,h⟩ := right_comparison
  obtain ⟨d,hd,hD⟩ := polynomial_loss C
  refine ⟨d,hd,?_⟩
  intro m g r₀ r B Δ hB hr hΔ
  obtain ⟨s,hs⟩ := factor_minor g _ (fun i => rightOp (r i)) (selected m)
    (left_det r₀) (h (fun i => (upperOp (g i)).comp (leftOp r₀)) r B (hd.trans hB) hr).1
  have heq : (fun t => (rightOp (r t)).comp ((upperOp (g t)).comp (leftOp r₀))) =
      fun t => transformed r₀ (r t) (g t) := funext fun t => (transformed_eq _ _ _).symm
  rw [heq,det_identity] at hs
  refine ⟨s,le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le (hd.trans hB)) 273)⟩
  exact (hΔ.trans hs).trans ((mul_le_mul_of_nonneg_right (hD B hB) (abs_nonneg _)).trans_eq (mul_comm _ _))

#print axioms polynomial_loss
#print axioms transported
end PaperII.YChart.Swap
