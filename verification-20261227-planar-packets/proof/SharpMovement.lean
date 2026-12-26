import SharpTensor

/-! II593. Compare the actual normalized cubic tensors at a point
and at its snapped center. The representative at the second point is
allowed a right orthogonal adjustment. Both norms are independent of it. -/
noncomputable section
open PaperI PaperII.CubicLocalComparison
open scoped Matrix Matrix.L2OpNorm
namespace PaperII.Adaptive

private theorem top_tensor_constant (F : CoefficientSpace 3) (p q : PhysicalSpace) (B : Mat) :
    affineJetTensor F q B 3 = affineJetTensor F p B 3 := by
  ext v
  have h := phase_derivative_center_transport F 3 p (q-p) (fun i => B *ᵥ v i)
  rw [show p+(q-p) = q by abel] at h
  simpa only [affineJetTensor_apply, Nat.sub_self, zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Nat.add_zero, prependDirections] using h

theorem cubic_size_change (P : CoefficientSpace 3) (x y : PhysicalSpace)
    (B D : PositiveFrame) {θ : ℝ} (ht : 0 ≤ θ)
    (hA : ‖B.val⁻¹ * D.val‖ ≤ 2) (he : ‖B.val⁻¹ * D.val-1‖ ≤ θ) :
    |cubicSize P y D.val - cubicSize P x B.val| ≤ 1134 * θ * cubicSize P x B.val := by
  have h := cubic_pullback_change (affineJetTensor P x B.val 3) _ ht hA he
  rw [← affineJetTensor_mul_frame, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr B.property.ne'), Matrix.one_mul,
    ← top_tensor_constant P x y D.val] at h
  exact h

theorem reciprocal_change {m n p θ : ℝ} (hm : 0 < m) (hn : 0 < n) (hp : 0 ≤ p)
    (ht : 0 ≤ θ) (ht' : θ ≤ coreRatio) (he : |n-m| ≤ 1134*θ*m) :
    |p/n - p/m| ≤ 2268*θ*(p/m) := by
  have hhalf : 1134*θ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 1134)).trans
      (by norm_num [coreRatio])
  have hmn : m ≤ 2*n := by
    linarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_right hhalf hm.le]
  have h : |m-n|/n ≤ 2268*θ := by
    rw [abs_sub_comm,div_le_iff₀ hn]
    exact (he.trans (mul_le_mul_of_nonneg_left hmn (by positivity))).trans_eq (by ring)
  rw [show p/n-p/m = (m-n)/n*(p/m) by field_simp; ring, abs_mul, abs_div, abs_of_pos hn,
    abs_of_nonneg (div_nonneg hp hm.le)]
  exact mul_le_mul_of_nonneg_right h (div_nonneg hp hm.le)

def SharpChange (lam : ℝ) (hlam : 0 < lam) (η b θ : ℝ)
    (P : CoefficientSpace 3) (x y : PhysicalSpace) : Prop :=
  let m := minimizingNorm lam hlam 3 (P,x)
  let n := minimizingNorm lam hlam 3 (P,y)
  (∃ D : PositiveFrame,
    (∀ E : PositiveFrame, FrameEnergy P y lam D.val ≤ FrameEnergy P y lam E.val) ∧
    ‖(minimizingFrame P x lam hlam).val⁻¹ * D.val - 1‖ ≤ θ) ∧
  |n - m| ≤ 1134*θ*m ∧
  |(η+n) - (η+m)| ≤ 1134*θ*(η+m) ∧
  |radius lam hlam η b P y - radius lam hlam η b P x| ≤ 2268*θ*radius lam hlam η b P x

theorem sharp_change_of_disp {lam : ℝ} {hlam : 0 < lam} {η b θ : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (ht : 0 < θ) (ht' : θ ≤ coreRatio)
    (P : CoefficientSpace 3) (x y : PhysicalSpace)
    (hd : physicalEuclideanNorm (((minimizingFrame P x lam hlam).val⁻¹).mulVec (y - x)) ≤
      4 * θ * radius lam hlam η b P x) : SharpChange lam hlam η b θ P x y := by
  let B := minimizingFrame P x lam hlam
  have hmin := minimizingFrame_is_minimum P x lam hlam
  have hN : 0 ≤ cubicSize P x B.val := tensorHSNorm_nonneg _
  have hs : 4*b ≤ localComparisonConstant :=
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4)).trans
      (by norm_num [radiusCap, localComparisonConstant])
  have htiny : 4*93312*b ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4*93312)).trans
      (by norm_num [radiusCap])
  rw [← radius_eq P x B lam hlam η b hmin] at hd
  obtain ⟨hd',herr⟩ := displacement hb (by norm_num : (0:ℝ) < 93312) ht
    (ht'.trans (by norm_num [coreRatio])) (Real.sqrt_pos.mpr hlam) hη hN hs htiny hd
  obtain ⟨D,hD,hA,_,he⟩ := cubic_minimizer_comparison P x y lam η hlam hη B hmin hd'
  have ha := he.trans herr
  have h := cubic_size_change P x y B D ht.le hA ha
  have h' : |η+cubicSize P y D.val - (η+cubicSize P x B.val)| ≤
      1134*θ*(η+cubicSize P x B.val) := by
    rw [add_sub_add_left_eq_sub]
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hη.le) (by positivity))
  refine ⟨⟨D,hD,ha⟩,?_⟩
  simp only [radius, minimizingNorm_eq lam hlam 3 (P,x) B hmin,
    minimizingNorm_eq lam hlam 3 (P,y) D hD, ← cubic_size_eq_jet]
  exact ⟨h,h',reciprocal_change (by positivity)
    (add_pos_of_pos_of_nonneg hη (tensorHSNorm_nonneg _)) (by positivity) ht.le ht' h'⟩

#print axioms cubic_size_change
#print axioms reciprocal_change
#print axioms sharp_change_of_disp
end PaperII.Adaptive
