import AdaptiveComparison
import RecoveredComparison

/-! II288, II311 and II599. Apply the comparison of actual adaptive
minimizers to passing labels. The enlarged dilation precedes the
choice of the small constant b in the radius. -/
open PaperI PaperII.CubicLocalComparison PaperII.DifferentialWeight
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.Adaptive

variable {lam : ℝ} {hlam : 0 < lam} {η b : ℝ} {P : CoefficientSpace 3}

def exactBound : ℝ := 4 * (5832:ℝ)^2

theorem exact_radius_pos (lam : ℝ) (hlam : 0 < lam) (η b : ℝ) (hη : 0 < η)
    (hb : 0 < b) (P : CoefficientSpace 3) (x : PhysicalSpace) :
    0 < radius lam hlam η b P x :=
  div_pos (mul_pos hb (Real.sqrt_pos.mpr hlam))
    (add_pos_of_pos_of_nonneg hη (jetTensorHSNorm_nonneg P x (minimizingFrame P x lam hlam).val 3))

theorem exact_carrier_eq (hη : 0 < η) (hb : 0 < b) (x : PhysicalSpace) :
    let B := minimizingFrame P x lam hlam
    (exactCarrier lam hlam η b P x).val = adaptiveRadius P x B b lam η • B.val := by
  dsimp only [exactCarrier]
  rw [carrier_val (exactLabel lam hlam η b P x) (exact_radius_pos lam hlam η b hη hb P x)]
  simp only [adaptiveRadius, exactLabel, radius, minimizingNorm, cubic_size_eq_jet]

theorem exact_comparison (lam : ℝ) (hlam : 0 < lam) (η b T : ℝ)
    (hη : 0 < η) (hb : 0 < b) (hT : 1 ≤ T)
    (hs : T*b ≤ localComparisonConstant) (P : CoefficientSpace 3) :
    ExactComparison lam hlam η b P T exactBound := by
  let B := fun z => minimizingFrame P z lam hlam
  have incl (z : PhysicalSpace) :
      frameBall z T (exactCarrier lam hlam η b P z).val ⊆
      frameClosedBall z (T * adaptiveRadius P z (B z) b lam η) (B z).val := by
    rw [exact_carrier_eq hη hb]
    simpa only [B, frameBall, Matrix.smul_mulVec_assoc, mul_smul] using
      (frameBall_subset_closed z (T * adaptiveRadius P z (B z) b lam η) (B z).val)
  dsimp only [ExactComparison]
  intro x y h
  obtain ⟨z,hx,hy⟩ := h
  have hm := adaptive_intersection P x y lam η b T hlam hη hb hT hs (B x) (B y)
    (minimizingFrame_is_minimum P x lam hlam) (minimizingFrame_is_minimum P y lam hlam)
    z (incl x hx) (incl y hy)
  rw [exact_carrier_eq hη hb, exact_carrier_eq hη hb]
  exact hm.1

theorem passing_comparison_uniform {δ D L : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hD : 0 < D) (hL : 0 < L)
    (ht : 1 ≤ testDilation L D) (hs : testDilation L D * b ≤ localComparisonConstant)
    (i : Label) (hi : passes lam hlam η b δ D i P)
    (j : Label) (hj : passes lam hlam η b δ D j P)
    (h : (frameBall i.c L (carrier i).val ∩ frameBall j.c L (carrier j).val).Nonempty) :
    ‖(carrier i).val⁻¹ * (carrier j).val‖ ≤ testBound D exactBound :=
  passing_comparison hη hb hδ hδ' hD hL
    (exact_comparison lam hlam η b _ hη hb ht hs P) i hi j hj h

#print axioms exact_radius_pos
#print axioms exact_carrier_eq
#print axioms exact_comparison
#print axioms passing_comparison_uniform
end PaperII.Adaptive
