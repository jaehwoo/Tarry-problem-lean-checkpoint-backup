import DAllocatedMoment
import PaidPhysical

/-! II870. Pay the shortest-side cutoff on half of its positive exponent.
The other half and both remaining side exponents give convergent sums.
The empty support and zero mass require no division. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember PaperII.LowDegrees MeasureTheory
open scoped Classical
namespace PaperII.DChart

theorem active_shape_sum {p T H u v w L : ℝ} {hL : 0 < L}
    (hp : 0 < p) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (active : CoarseShapeIndex L hL → Prop) (f : CoarseShapeIndex L hL → ℝ)
    (hf : ∀ d, 0 ≤ f d)
    (hcut : ∀ d, active d → d.val 0 ≤ H)
    (hb : ∀ d, f d ≤ T*(d.val 0)^u*(d.val 1)^v*(d.val 2)^w) :
    (∑ d, if active d then (f d)^(p⁻¹) else 0) ≤
      T^(1/p)*H^(u/(2*p))*dyadicLpConstant p u v w := by
  let Q := T^(1/p)*H^(u/(2*p))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hd (d : CoarseShapeIndex L hL) (i : Fin 3) : 0 < d.val i :=
    ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 i).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (coarseShapeIndex_sum_three_powers_le L hL (u/(2*p)) (v/p) (w/p)
      (by positivity) (by positivity) (by positivity)) hQ)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  have h₂ := Real.rpow_nonneg (hd d 1).le (v/p)
  have h₃ := Real.rpow_nonneg (hd d 2).le (w/p)
  split
  · next ha =>
      refine (Real.rpow_le_rpow (hf d) (hb d) (by positivity : 0 ≤ p⁻¹)).trans ?_
      rw [shape_power_root T _ _ _ p u v w hT (hd d 0) (hd d 1) (hd d 2)]
      have hh := half_power_cutoff _ _ _ _ (hd d 0) hp hu (hcut d ha)
      have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hT (1/p))) h₂) h₃
      simpa only [Q, mul_assoc] using ht
  · exact mul_nonneg hQ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (hd d 0).le _) h₂) h₃)

#print axioms active_shape_sum
end PaperII.DChart
