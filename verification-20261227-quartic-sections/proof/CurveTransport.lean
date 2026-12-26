import RegularCorrectionPacking
import PaperILean.OriginalUpperIntegralBounds
import PaperILean.OriginalGaussRelativeFrameIntegration
import BinCount

/-! Paper I I1424–1442. Translate a corrected unit interval by the
left endpoint of the curve. The absolute position of the frame does
not enter the estimate, even when the first physical side is small. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularCorrectionPacking Set
open scoped Matrix Matrix.L2OpNorm
namespace PaperII.Anchors

private theorem move (g h : Gp) :
    originalUpperLinearMatrix (originalUpperAffineComp g h) =
        originalUpperLinearMatrix g * originalUpperLinearMatrix h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalUpperLinearMatrix,originalUpperAffineComp,Matrix.mul_apply,Fin.sum_univ_three] <;>
    ring

private def off (g : Gp) : PhysicalSpace := ![g 2,g 4,g 5]

private theorem motion (g h : Gp) :
    off (originalUpperAffineComp g h) = off g + originalUpperLinearMatrix g *ᵥ off h := by
  ext i
  fin_cases i <;>
    simp [off, originalUpperAffineComp,originalUpperLinearMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;>
    ring

theorem left_radius (c g h : Gp) :
    sourceRelativeRadius (originalUpperAffineComp c g) (originalUpperAffineComp c h)
      = sourceRelativeRadius g h := by
  let B := originalUpperLinearMatrix
  have hv : IsUnit (B c).det := by
    have hdet : (B c).det = 1 := by
      simp [B, originalUpperLinearMatrix, Matrix.det_fin_three]
    rw [hdet]
    exact isUnit_one
  have hl (a : Gp) : (B (originalUpperAffineComp c a))⁻¹ * B c = (B a)⁻¹ := by
    unfold B
    rw [move, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hv, Matrix.mul_one]
  have hlin : (B (originalUpperAffineComp c g))⁻¹ * B (originalUpperAffineComp c h)
      = (B g)⁻¹ * B h := by
    rw [show B (originalUpperAffineComp c h) = B c * B h from move c h, ← Matrix.mul_assoc, hl]
  have ht : (B (originalUpperAffineComp c g))⁻¹ *ᵥ
      (off (originalUpperAffineComp c h) - off (originalUpperAffineComp c g))
      = (B g)⁻¹ *ᵥ (off h - off g) := by
    rw [motion, motion, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hl]
  unfold B at hlin ht
  unfold off at ht
  unfold sourceRelativeRadius
  rw [hlin, ht]

private theorem move_norm (x r : Gp) {D : ℝ} (hD : 1 ≤ D) (hx : ‖x‖ ≤ D) (hr : ‖r‖ ≤ 4) :
    ‖originalUpperAffineComp x r‖ ≤ 16*D := by
  have h (i : Fin 6) : |x i| ≤ D := (norm_le_pi_norm _ i).trans hx
  have u (i : Fin 6) : |r i| ≤ 4 := (norm_le_pi_norm _ i).trans hr
  have hh (i j : Fin 6) : |x i*r j| ≤ D*4 := by
    rw [abs_mul]
    exact mul_le_mul (h i) (u j) (abs_nonneg _) (by linarith)
  have hs (i : Fin 6) : |x i + r i| ≤ D+4 := (abs_add_le _ _).trans (add_le_add (h i) (u i))
  have hu (i j k : Fin 6) : |x i + r i + x j*r k| ≤ D+4+D*4 :=
    (abs_add_le _ _).trans (add_le_add (hs i) (hh j k))
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 16*D by linarith)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [originalUpperAffineComp]
  · exact (hs _).trans (by linarith)
  · exact (hu _ _ _).trans (by linarith)
  · exact ((abs_add_le _ _).trans (add_le_add (hu _ _ _) (hh _ _))).trans (by linarith)
  · exact (hs _).trans (by linarith)
  · exact (hu _ _ _).trans (by linarith)
  · exact (hs _).trans (by linarith)

theorem corrected_transport {a b x y K : ℝ} (f v : ℝ → Gp)
    (hK : 1 ≤ K) (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (hv : ContinuousOn v (Icc a b))
    (hs : ∀ t ∈ Icc a b, ‖originalAffineBodyCoordinates (f t) (v t)‖ ≤ K)
    (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) (hh : y-x ≤ 1)
    (g r : Gp) (hr : ‖r‖ ≤ 1) (hc : originalUpperAffineComp g r = f y) :
    ∃ u : Gp, g = originalUpperAffineComp (f x) u ∧ ‖u‖ ≤ 64*K^3 := by
  have h0 := zero_le_one.trans hK
  have hsub := Icc_subset_Icc hx hy
  have hbound := (originalUpperRelativeFrame_derivative_norm_bounds f v (fun _ => K) x y hxy
    (hv.mono hsub) (fun t ht => hd t (hsub ht)) intervalIntegrable_const
    (fun _ _ => h0) (fun t ht => hs t (hsub ht))).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hlo := mul_nonneg (sub_nonneg.mpr hxy) h0
  have hhi : (y-x)*K ≤ K := mul_le_of_le_one_left h0 hh
  have hR : ‖originalUpperRelativeFrame (f x) (f y)‖ ≤ 4*K^3 := by
    refine hbound.trans ((mul_le_mul hhi
      (pow_le_pow_left₀ (by linarith) (show 1+(y-x)*K ≤ 2*K by linarith) 2)
      (sq_nonneg _) h0).trans_eq (by ring))
  refine ⟨originalUpperAffineComp (originalUpperRelativeFrame (f x) (f y))
    (originalUpperAffineInv r), ?_, ?_⟩
  · have hzero (z : Gp) : originalUpperAffineComp 0 z = z ∧ originalUpperAffineComp z 0 = z := by
      constructor <;> ext i <;> fin_cases i <;> simp [originalUpperAffineComp]
    rw [← originalUpperAffineComp_assoc, originalUpperRelativeFrame, ← originalUpperAffineComp_assoc,
      (originalUpperAffineComp_inv _).2, (hzero _).1, ← hc, originalUpperAffineComp_assoc,
      (originalUpperAffineComp_inv _).2, (hzero _).2]
  · have hri : ‖originalUpperAffineInv r‖ ≤ 4 :=
      (originalUpperAffineInv_norm_bound r 1 zero_le_one hr).trans (by norm_num)
    exact (move_norm _ _ (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ hK)) hR hri).trans_eq (by ring)

#print axioms left_radius
#print axioms corrected_transport
end PaperII.Anchors
