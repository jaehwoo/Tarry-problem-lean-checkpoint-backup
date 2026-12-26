import AnnularWeighted
import Mathlib.Analysis.MeanInequalitiesPow

/-! II641. The same real constant is used in both moment hypotheses.
The conclusion refers to the actual sum, with overlapping supports allowed. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}


theorem add_moment (M : Bool → Phase → ℝ) (p R H : ℝ) (hp : 1 ≤ p)
    (hn : ∀ t x, 0 ≤ M t x)
    (hi : ∀ t, Integrable (fun x => M t x ^ p) (shell R) ∧
      (∫ x, M t x ^ p ∂shell R) ≤ H) :
    Integrable (fun x => (M true x + M false x)^p) (shell R) ∧
    (∫ x, (M true x + M false x)^p ∂shell R) ≤ (2:ℝ)^p * H := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hme (t) : AEMeasurable (M t) (shell R) := by
    have he : (fun x => (M t x ^ p) ^ p⁻¹) = M t :=
      funext fun x => Real.rpow_rpow_inv (hn t x) hp'.ne'
    rw [← he]
    exact (hi t).1.aestronglyMeasurable.aemeasurable.pow_const _
  have hpt (x) : (M true x + M false x)^p ≤
      (2:ℝ)^(p-1)*(M true x ^ p + M false x ^ p) := by
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow
      ⟨M true x,hn true x⟩ ⟨M false x,hn false x⟩ hp
    exact_mod_cast h
  have hmajor := ((hi true).1.add (hi false).1).const_mul ((2:ℝ)^(p-1))
  have hint : Integrable (fun x => (M true x + M false x)^p) (shell R) := by
    apply hmajor.mono' (((hme true).add (hme false)).pow_const p).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (hn true x) (hn false x)) p)).trans_le
        (hpt x)
  refine ⟨hint,(integral_mono hint hmajor hpt).trans ?_⟩
  change (∫ x, (2:ℝ)^(p-1)*(M true x ^ p + M false x ^ p) ∂shell R) ≤ _
  rw [integral_const_mul, integral_add (hi true).1 (hi false).1]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hi true).2 (hi false).2)
    (by positivity : 0 ≤ (2:ℝ)^(p-1))).trans_eq ?_
  rw [Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem combined_incidence (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b R p H : ℝ) (d : Shapes) (hp : 1 ≤ p) :
    let M := fun t => incidence g U a L hL K b t d
    (∀ t, Integrable (fun x => M t x ^ p) (shell R) ∧
      (∫ x, M t x ^ p ∂shell R) ≤ H) →
    Integrable (fun x => (M true x + M false x)^p) (shell R) ∧
    (∫ x, (M true x + M false x)^p ∂shell R) ≤ (2:ℝ)^p * H :=
  add_moment _ p R H hp fun _ x => mass_nonneg _ _ x fun i _ => weight_pos g a i

#print axioms add_moment
#print axioms combined_incidence
