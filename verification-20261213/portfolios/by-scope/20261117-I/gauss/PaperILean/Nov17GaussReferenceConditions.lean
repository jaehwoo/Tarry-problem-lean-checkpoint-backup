import PaperILean.GaussAtlasPublished
import PaperILean.GaussAtlasStoppedComparison

noncomputable section

namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open scoped BigOperators

theorem matched_diagonal_reference_apply (dir : Fin 4) (s r : ℝ) (hr : r≠0) (u : Tangent) :
    matchedGaussStripReference dir s r 0 hr u =
      ![stripFirstLinear dir s u 0/r,stripFirstLinear dir s u 1] := by
  ext i
  change (![(stripFirstLinear dir s u 0-0*stripFirstLinear dir s u 1)/r,
    stripFirstLinear dir s u 1] : Tangent) i = _
  simp

theorem matched_diagonal_reference_symm_apply (dir : Fin 4) (s r : ℝ) (hr : r≠0) (u : Tangent) :
    (matchedGaussStripReference dir s r 0 hr).symm u =
      let v : Tangent := ![r*u 0,u 1]
      ![planarDirectionSign dir*v (planarDirectionI dir),
        v (planarDirectionK dir)-s*(planarDirectionSign dir*v (planarDirectionI dir))] := by
  change (stripFirstEquiv dir s).symm (physicalGaussLinearEquiv r 0 hr u) = _
  simp only [physicalGaussLinearEquiv_apply,zero_mul,add_zero]
  rfl

theorem matched_diagonal_reference_norms (dir : Fin 4) (s r R : ℝ) (hr : r≠0)
    (hR : 1≤R) (hs : |s|≤R) (hrr : |r|≤R) (hri : |r⁻¹|≤R) :
    let G := matchedGaussStripReference dir s r 0 hr
    ‖(G : Tangent →L[ℝ] Tangent)‖ ≤ 2*R^2 ∧
      ‖(G.symm : Tangent →L[ℝ] Tangent)‖ ≤ 2*R^2 := by
  intro G
  have hR0 : 0≤R := zero_le_one.trans hR
  have hR2 : R≤R^2 := by nlinarith
  have hSig : |planarDirectionSign dir|=1 := by fin_cases dir <;> norm_num [planarDirectionSign]
  have hcoord (u : Tangent) (i : Fin 2) : |u i|≤‖u‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
  have hStrip (u : Tangent) (i : Fin 2) : |stripFirstLinear dir s u i| ≤ (R+1)*‖u‖ := by
    rw [stripFirstLinear_apply]
    split
    · rw [abs_mul,hSig,one_mul]
      exact (hcoord u 0).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    · calc
        _ ≤ |s*u 0|+|u 1| := abs_add_le _ _
        _ ≤ R*‖u‖+‖u‖ := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul hs (hcoord u 0) (abs_nonneg _) hR0) (hcoord u 1)
        _ = _ := by ring
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [ContinuousLinearEquiv.coe_coe, matched_diagonal_reference_apply]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · change |stripFirstLinear dir s u 0/r| ≤ _
      rw [div_eq_mul_inv,abs_mul]
      calc
        _ ≤ ((R+1)*‖u‖)*R := mul_le_mul (hStrip u 0) hri (abs_nonneg _) (by positivity)
        _ = ((R+1)*R)*‖u‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    · change |stripFirstLinear dir s u 1| ≤ _
      exact (hStrip u 1).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [ContinuousLinearEquiv.coe_coe, matched_diagonal_reference_symm_apply]
    let v : Tangent := ![r*u 0,u 1]
    have hv (j : Fin 2) : |v j|≤R*‖u‖ := by
      fin_cases j
      · change |r*u 0|≤_
        rw [abs_mul]
        exact mul_le_mul hrr (hcoord u 0) (abs_nonneg _) hR0
      · exact (hcoord u 1).trans (le_mul_of_one_le_left (norm_nonneg _) hR)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    fin_cases j
    · change |planarDirectionSign dir*v (planarDirectionI dir)|≤_
      rw [abs_mul,hSig,one_mul]
      exact (hv _).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
    · change |v (planarDirectionK dir)-s*(planarDirectionSign dir*v (planarDirectionI dir))|≤_
      calc
        _ ≤ |v (planarDirectionK dir)|+|s*(planarDirectionSign dir*v (planarDirectionI dir))| := abs_sub _ _
        _ ≤ R*‖u‖+R*(R*‖u‖) := by
          rw [abs_mul,abs_mul,hSig,one_mul]
          exact add_le_add (hv _) (mul_le_mul hs (hv _) (abs_nonneg _) hR0)
        _ = (R+R^2)*‖u‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end PaperI.GaussAtlas
