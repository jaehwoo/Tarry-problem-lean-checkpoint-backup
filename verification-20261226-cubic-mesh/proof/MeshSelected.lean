import AnnularWeighted
import WeightedSubincidence

/-! II639. The centres of two labels selected at the same phase cannot
belong to one another's open cores. This also works across radius bins. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}


theorem chosen_of_hit (g : Grid θ l u X) {U : Set PhysicalSpace} {a : PhysicalSpace → ℂ}
    {L : ℝ} {hL : 0 < L} {K b : ℝ} {above : Bool} {i : g.Key} {P : CoefficientSpace 3}
    (hp : P ∈ hit g U a L hL K b above i) : i ∈ chosen g L hL K b P := by
  cases above <;> exact hp.1

theorem core_separation (g : Grid θ l u X) (hl : 0 < l) (hu : l ≤ u)
    {L : ℝ} {hL : 0 < L} {K b : ℝ} {P : CoefficientSpace 3}
    {i k : g.Key} (hi : i ∈ chosen g L hL K b P) (hk : k ∈ chosen g L hL K b P)
    (hne : i ≠ k) :
    let j := g.label bump
    (j k).c ∉ frameBall (j i).c (coreRatio * l) (j i).B.val := by
  intro j hc
  have hpos : 0 < coreRatio := by norm_num [coreRatio]
  let test := fun Q m => passes L hL (cubicThreshold K) b (14*θ) radiusFactor (j m) Q
  have hdis := select_disjoint g.family j coreRatio test P hi hk hne
  have hρ (m : g.Key) : 0 < (j m).ρ := scale_pos g.hu m.1
  have hs : l ≤ (j i).ρ := (scale_bounds hl hu (g.label_mem bump i
    (select_mem g.family j coreRatio test P hi).1).2.1).1
  have hin : (j k).c ∈ core coreRatio (j i) := by
    rw [core,carrier_ball _ _ (hρ i)]
    apply mem_frameBall_of_normalized_displacement (j i).B _ _ _ (mul_pos hpos (hρ i))
    exact (frameBall_normalized_displacement_lt _ _ (mul_pos hpos hl) (j i).B hc).trans_le
      (mul_le_mul_of_nonneg_left hs hpos.le)
  refine Set.disjoint_left.mp hdis hin ?_
  change (j k).c ∈ core coreRatio (j k)
  rw [core, carrier_ball _ _ (hρ k)]
  have hs' := mul_pos hpos (hρ k)
  exact mem_frameBall_of_normalized_displacement (j k).B _ _ _ hs'
    (by simpa [physicalEuclideanNorm_zero] using hs')

#print axioms chosen_of_hit
#print axioms core_separation
