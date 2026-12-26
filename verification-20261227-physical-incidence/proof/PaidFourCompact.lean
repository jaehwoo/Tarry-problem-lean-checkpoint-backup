import PaidSetup
import PaperILean.AnisotropicSkewBounds
import PaperILean.OriginalUpperIntegralBounds

/-! II5150–5152. All original labels are retained, including repeated
representatives. A polynomial coordinate bound supplies one radius covering
the bin in both relative linear directions and in translation. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularCorrectionPacking PaperI.GlobalChart
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperII.LowDegrees

private theorem compact_linear {H : ℝ} {r : Gp} (hH : 1 ≤ H) (hr : ‖r‖ ≤ H) :
    ‖originalUpperLinearMatrix r‖ ≤ 3*H := by
  have he (i : Fin 6) : |r i| ≤ H := (norm_le_pi_norm _ i).trans hr
  have h0 := zero_le_one.trans hH
  apply matrix_opNorm_le_three_mul_entry_bound _ _ h0
  intro i j
  fin_cases i <;> fin_cases j <;> simp [originalUpperLinearMatrix,hH,h0,he]

private theorem compact_inv (r : Gp) :
    (originalUpperLinearMatrix r)⁻¹ = originalUpperLinearMatrix (originalUpperAffineInv r) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalUpperLinearMatrix,originalUpperAffineInv,Matrix.mul_apply,Matrix.one_apply,
      Fin.sum_univ_three]
  ring

private theorem compact_inverse {H : ℝ} {r : Gp} (hH : 1 ≤ H) (hr : ‖r‖ ≤ H) :
    ‖(originalUpperLinearMatrix r)⁻¹‖ ≤ 12*H^3 := by
  have h0 := zero_le_one.trans hH
  have hi : ‖originalUpperAffineInv r‖ ≤ 4*H^3 := by
    refine (originalUpperAffineInv_norm_bound r H h0 hr).trans ?_
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+H) (show 1+H ≤ 2*H by linarith) 2
    exact (mul_le_mul_of_nonneg_left hh h0).trans_eq (by ring)
  rw [compact_inv]
  exact (compact_linear (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ hH)) hi).trans_eq (by ring)

private theorem compact_offset {H : ℝ} {r : Gp} (hH : 1 ≤ H) (hr : ‖r‖ ≤ H) :
    physicalEuclideanNorm ![r 2,r 4,r 5] ≤ 3*H := by
  have hi (i : Fin 6) : |r i| ≤ H := (norm_le_pi_norm _ i).trans hr
  have h0 := zero_le_one.trans hH
  have hx := coordinateL2Norm_le_of_component_bound (![r 2,r 4,r 5] : PhysicalSpace) H h0
    (by intro i; fin_cases i <;> simpa using hi _)
  change physicalEuclideanNorm (![r 2,r 4,r 5] : PhysicalSpace) ≤ _ at hx
  norm_num only [Fintype.card_fin] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩) h0)

theorem compact_relative {H : ℝ} {g h : Gp} (hH : 1 ≤ H)
    (hg : ‖g‖ ≤ H) (hh : ‖h‖ ≤ H) : sourceRelativeRadius g h ≤ 72*H^4 := by
  have h0 := zero_le_one.trans hH
  have hlin {u v : Gp} (hu : ‖u‖ ≤ H) (hv : ‖v‖ ≤ H) :
      ‖(originalUpperLinearMatrix u)⁻¹ * originalUpperLinearMatrix v‖ ≤ 72*H^4 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul (compact_inverse hH hu)
      (compact_linear hH hv) (norm_nonneg _) (by positivity)).trans ?_)
    nlinarith [show 0 ≤ H^4 by positivity]
  rw [sourceRelativeRadius,max_le_iff,max_le_iff]
  refine ⟨hlin hg hh,?_,?_⟩
  · have hd : (originalUpperLinearMatrix g).det ≠ 0 := by
      simp [originalUpperLinearMatrix,Matrix.det_fin_three]
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
    exact hlin hh hg
  · refine (physicalEuclideanNorm_mulVec_le_opNorm _ _).trans ?_
    have ht : physicalEuclideanNorm (![h 2,h 4,h 5] - ![g 2,g 4,g 5]) ≤ 6*H := by
      rw [physicalEuclideanNorm,coordinateL2Norm_eq_norm,map_sub]
      exact (norm_sub_le ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm ![h 2,h 4,h 5])
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm ![g 2,g 4,g 5])).trans (by
        have h₁ := compact_offset hH hh
        have h₂ := compact_offset hH hg
        rw [physicalEuclideanNorm,coordinateL2Norm_eq_norm] at h₁ h₂
        linarith)
    exact (mul_le_mul (compact_inverse hH hg) ht (physicalEuclideanNorm_nonneg _)
      (by positivity)).trans_eq (by ring)

theorem compact_card {κ ρ : Type} [Fintype κ] (q : κ → ρ) (g : κ → Gp) (b : ρ) (t : ℕ)
    {P Λ : ℝ} (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hp : BinPacking q g Finset.univ Λ 24)
    (hg : ∀ j, q j = b → ‖g j‖ ≤ P^t) :
    ((Finset.univ.filter (fun j => q j = b)).card : ℝ) ≤ P^((7+t*4)*24) * Λ := by
  have h1 : 1 ≤ P := by linarith
  have h0 : 0 < P := by linarith
  have hR : 2 ≤ P^(7+t*4) :=
    hP.trans (le_self_pow₀ h1 (by omega))
  have hx : 72*(P^t)^4 ≤ P^(7+t*4) := by
    rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (72:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ (by norm_num) hP _))
      (by positivity)
  by_cases hz : ∃ z, q z = b
  · obtain ⟨z,hz⟩ := hz
    rw [pow_mul P (7+t*4) 24,mul_comm]
    refine le_trans ?_ (hp z (Finset.mem_univ _) _ hR)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'.trans hz.symm,
      (compact_relative (one_le_pow₀ h1) (hg z hz) (hg j hj')).trans hx⟩
  · have he : (Finset.univ.filter (fun j => q j = b)) = ∅ := by
      exact Finset.filter_eq_empty_iff.mpr fun i _ hi => hz ⟨i,hi⟩
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

#print axioms compact_relative
#print axioms compact_card
end PaperII.LowDegrees
