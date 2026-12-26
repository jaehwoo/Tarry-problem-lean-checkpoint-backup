import AdaptiveCover

/-! II593. A quantitative near-identity estimate for cubic pullback,
with the full ordered Hilbert--Schmidt norm. -/
noncomputable section
open PaperI PaperII.CubicLocalComparison
open scoped Matrix Matrix.L2OpNorm
namespace PaperII.Adaptive

private theorem product_change {x y z a b c θ : ℝ}
    (ht : 0 ≤ θ) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : |a-x| ≤ θ) (hf : |b-y| ≤ θ) (hg : |c-z| ≤ θ) :
    |a*b*c - x*y*z| ≤ 7*θ := by
  rw [show a*b*c-x*y*z = (a-x)*b*c + x*(b-y)*c + x*y*(c-z) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  · simp only [abs_mul]
    have h₁ := mul_le_mul (mul_le_mul he hb (abs_nonneg _) ht) hc (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (mul_le_mul hx hf (abs_nonneg _) zero_le_one) hc (abs_nonneg _)
      (by positivity)
    have h₃ := mul_le_mul (mul_le_mul hx hy (abs_nonneg _) zero_le_one) hg (abs_nonneg _)
      (by norm_num)
    linarith

theorem cubic_frame_entry_change (A : Mat) {θ : ℝ} (ht : 0 ≤ θ)
    (hA : ‖A‖ ≤ 2) (he : ‖A-1‖ ≤ θ)
    (a b : Fin 3 → Fin 3) :
    |tensorFrameMatrix 3 A a b - tensorFrameMatrix 3 1 a b| ≤ 7*θ := by
  have hb (i j) : |A i j| ≤ 2 :=
    (frame_entry_le_of_euclidean_bound _ _ (physicalEuclideanNorm_mulVec_le_opNorm A) i j).trans hA
  have hi (i j) : |(1 : Mat) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  have hd (i j) : |A i j - (1 : Mat) i j| ≤ θ :=
    (frame_entry_le_of_euclidean_bound _ _ (physicalEuclideanNorm_mulVec_le_opNorm (A-1)) i j).trans he
  simp only [tensorFrameMatrix, Fin.prod_univ_three]
  exact product_change ht (hb _ _) (hb _ _) (hi _ _) (hi _ _) (hd _ _) (hd _ _) (hd _ _)

theorem cubic_pullback_change (T : TensorSpace 3) (A : Mat) {θ : ℝ}
    (ht : 0 ≤ θ) (hA : ‖A‖ ≤ 2) (he : ‖A-1‖ ≤ θ) :
    |tensorHSNorm (T.compContinuousLinearMap (fun _ => frameLinearMap A)) - tensorHSNorm T| ≤
      1134 * θ * tensorHSNorm T := by
  let f := tensorCoordinates (T.compContinuousLinearMap (fun _ => frameLinearMap A))
  let g := tensorCoordinates T
  have hi : T.compContinuousLinearMap (fun _ => frameLinearMap 1) = T := by
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, frameLinearMap_apply,
      Matrix.one_mulVec]
  have hc (b : Fin 3 → Fin 3) : |(f-g) b| ≤ 189*θ*tensorHSNorm T := by
    have eq : g b = ∑ a, tensorFrameMatrix 3 1 a b * tensorCoordinates T a := by
      rw [← tensorCoordinates_frame_matrix T 1 b, hi]
    rw [Pi.sub_apply,eq]
    unfold f
    rw [tensorCoordinates_frame_matrix, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _a : Fin 3 → Fin 3, 7*θ*tensorHSNorm T := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul (cubic_frame_entry_change A ht hA he a b)
          (abs_tensorCoordinates_le_HS T a) (abs_nonneg _) (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        ring
  have hp := tensorHSNorm_nonneg T
  have h : |coordinateL2Norm f - coordinateL2Norm g| ≤ coordinateL2Norm (f-g) := by
    simp only [coordinateL2Norm_eq_norm,map_sub]
    exact abs_norm_sub_norm_le _ _
  apply (h.trans (coordinateL2Norm_le_of_component_bound _ _ (by positivity) hc)).trans
  have hs : Real.sqrt (Fintype.card (Fin 3 → Fin 3) : ℝ) ≤ 6 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num [Fintype.card_fun]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 189*θ*tensorHSNorm T)).trans_eq
    (by ring)

#print axioms cubic_frame_entry_change
#print axioms cubic_pullback_change
end PaperII.Adaptive
