import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative existence and uniqueness for the closed correction balls in
Paper I I1420–1422. The same bound applies to the five- and six-output maps. -/

namespace PaperI.RegularCorrectionQuantitative

open Metric
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A closed source ball of radius `radius` covers the closed target ball of radius
`radius / (2 * inverseBound)`, with unique roots in the whole source ball.
The proof uses the quantitative contraction result from mathlib. -/
theorem existsUnique_correction_of_derivative_bound
    (f : E → F) (D : E → E →L[ℝ] F) (A : E ≃L[ℝ] F) (center : E)
    (radius inverseBound : ℝ) (hradius : 0 ≤ radius) (hinverseBound : 0 < inverseBound)
    (hinverse : ‖(A.symm : F →L[ℝ] E)‖ ≤ inverseBound)
    (hderiv : ∀ x ∈ closedBall center radius, HasFDerivAt f (D x) x)
    (hclose : ∀ x ∈ closedBall center radius,
      ‖D x - (A : E →L[ℝ] F)‖ ≤ (2 * inverseBound)⁻¹)
    (q : F) (hq : q ∈ closedBall (f center) (radius / (2 * inverseBound))) :
    ∃! x : closedBall center radius, f x = q := by
  let c : ℝ≥0 := ⟨(2 * inverseBound)⁻¹, by positivity⟩
  have happrox : ApproximatesLinearOn f (A : E →L[ℝ] F) (closedBall center radius) c := by
    intro x hx y hy
    have hdiff : ∀ u ∈ closedBall center radius,
        HasFDerivWithinAt (fun z => f z - A z) (D u - (A : E →L[ℝ] F))
          (closedBall center radius) u := fun u hu =>
      ((hderiv u hu).sub (A : E →L[ℝ] F).hasFDerivAt).hasFDerivWithinAt
    have hbound := (convex_closedBall center radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff hclose hy hx
    convert hbound using 2
    simp only [map_sub]
    abel
  let rightInverse : (A : E →L[ℝ] F).NonlinearRightInverse :=
    { toFun := A.symm
      nnnorm := ⟨inverseBound, hinverseBound.le⟩
      bound' := fun y => ((A.symm : F →L[ℝ] E).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hinverse (norm_nonneg _))
      right_inv' := A.apply_symm_apply }
  have hq' : q ∈ closedBall (f center) (((rightInverse.nnnorm : ℝ)⁻¹ - c) * radius) := by
    convert hq using 2
    change (inverseBound⁻¹ - (2 * inverseBound)⁻¹) * radius = radius / (2 * inverseBound)
    field_simp
    ring
  obtain ⟨x, hx, hfx⟩ :=
    happrox.surjOn_closedBall_of_nonlinearRightInverse rightInverse hradius (fun _ hx => hx) hq'
  refine ⟨⟨x, hx⟩, hfx, fun y hy => Subtype.ext ?_⟩
  change f y.val = q at hy
  have hnorm := happrox y.val y.property x hx
  rw [hy, hfx, sub_self, zero_sub, norm_neg] at hnorm
  have hnorm' : ‖y.val - x‖ ≤ inverseBound * ‖A (y.val - x)‖ := by
    have hh := rightInverse.bound' (A (y.val - x))
    change ‖A.symm (A (y.val - x))‖ ≤ inverseBound * ‖A (y.val - x)‖ at hh
    simpa only [A.symm_apply_apply] using hh
  have hhalf : inverseBound * (c : ℝ) = 1 / 2 := by
    change inverseBound * (2 * inverseBound)⁻¹ = 1 / 2
    field_simp
    ring
  have hsmall : ‖y.val - x‖ ≤ (1 / 2 : ℝ) * ‖y.val - x‖ := calc
    _ ≤ inverseBound * ‖A (y.val - x)‖ := hnorm'
    _ ≤ inverseBound * ((c : ℝ) * ‖y.val - x‖) :=
      mul_le_mul_of_nonneg_left hnorm hinverseBound.le
    _ = (1 / 2 : ℝ) * ‖y.val - x‖ := by rw [← mul_assoc, hhalf]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- The derivative proximity follows from a second derivative bound on the source
ball and a bound on the product of the source radius and that second derivative. -/
theorem existsUnique_correction_of_second_derivative_bound
    (f : E → F) (D : E → E →L[ℝ] F) (DD : E → E →L[ℝ] (E →L[ℝ] F))
    (A : E ≃L[ℝ] F) (center : E) (radius inverseBound secondBound : ℝ)
    (hradius : 0 ≤ radius) (hinverseBound : 0 < inverseBound)
    (hsecondBound : 0 ≤ secondBound)
    (hinverse : ‖(A.symm : F →L[ℝ] E)‖ ≤ inverseBound)
    (hcenter : D center = (A : E →L[ℝ] F))
    (hderiv : ∀ x ∈ closedBall center radius, HasFDerivAt f (D x) x)
    (hsecondDeriv : ∀ x ∈ closedBall center radius, HasFDerivAt D (DD x) x)
    (hsecond : ∀ x ∈ closedBall center radius, ‖DD x‖ ≤ secondBound)
    (hsmall : secondBound * radius ≤ (2 * inverseBound)⁻¹)
    (q : F) (hq : q ∈ closedBall (f center) (radius / (2 * inverseBound))) :
    ∃! x : closedBall center radius, f x = q := by
  refine existsUnique_correction_of_derivative_bound f D A center radius inverseBound
    hradius hinverseBound hinverse hderiv (fun x hx => ?_) q hq
  rw [← hcenter]
  calc
    ‖D x - D center‖ ≤ secondBound * ‖x - center‖ :=
      (convex_closedBall center radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy => (hsecondDeriv y hy).hasFDerivWithinAt) hsecond
        (mem_closedBall_self hradius) hx
    _ ≤ secondBound * radius :=
      mul_le_mul_of_nonneg_left (dist_eq_norm x center ▸ mem_closedBall.mp hx) hsecondBound
    _ ≤ (2 * inverseBound)⁻¹ := hsmall

#print axioms existsUnique_correction_of_derivative_bound
#print axioms existsUnique_correction_of_second_derivative_bound

end PaperI.RegularCorrectionQuantitative
