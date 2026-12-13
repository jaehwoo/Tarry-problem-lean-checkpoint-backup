import PaperILean.OriginalGaussLiftFrameWindow
import PaperILean.OriginalGaussFrozenBodyBounds

/-! The actual tangential pivot and Hessian determinant have additive
margins in the initial normalized frame. The same estimates control the
distance of the exact re-normalization from the identity. -/
noncomputable section
namespace PaperI
open Set Metric Filter
open scoped Topology

def originalGaussReadoutHessianDet (G : PhysicalSpace → ℝ) (x : PhysicalSpace) : ℝ :=
  originalGaussNormalHessian G x ![1,0] ![1,0] *
    originalGaussNormalHessian G x ![0,1] ![0,1] -
  originalGaussNormalHessian G x ![1,0] ![0,1] *
    originalGaussNormalHessian G x ![0,1] ![1,0]

theorem originalGauss_readout_normalized_at_origin {k m : ℕ}
    (F : CoefficientSpace k) (hm : 2 ≤ m)
    (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane)
    (hc : ContDiffAt ℝ 2 c ![Y a,a 1])
    (hroot : ∀ᶠ v in 𝓝 (![Y a,a 1] : OriginalGaussPlane),
      originalNormalPhase F (m-1) (originalNormalLift c v) = 0)
    (hslope : originalGaussCy c ![Y a,a 1] = a 0)
    (hk : originalNormalPhase F m (originalNormalLift c ![Y a,a 1]) ≠ 0)
    (hr : originalGaussR c ![Y a,a 1] ≠ 0) :
    let J := originalUpperCoefficientPullback F (originalGaussFrameField c Y a)
    let G := originalNormalPhase J (m-1)
    originalGaussNormalGradient G 0 ![0,1] = 0 ∧
      originalGaussNormalHessian G 0 ![1,0] ![0,1] = 0 ∧
      originalGaussNormalHessian G 0 ![1,0] ![1,0] = originalGaussR c ![Y a,a 1] ∧
      originalGaussReadoutHessianDet G 0 = (originalGaussGraphHessian c ![Y a,a 1]).det := by
  let g := originalGaussFrameField c Y a
  let J := originalUpperCoefficientPullback F g
  let G := originalNormalPhase J (m-1)
  let b := originalGaussGraphPullback g c
  let v : OriginalGaussPlane := ![Y a,a 1]
  have hv : originalGaussGraphBaseChange g 0 = v := originalGaussFrameField_base_zero c Y a
  have hb : ContDiffAt ℝ 2 b 0 := originalGaussGraphPullback_contDiffAt g c 0 2 (hv.symm ▸ hc)
  have hbRoot : ∀ᶠ w in 𝓝 (0 : OriginalGaussPlane), G (originalNormalLift b w) = 0 :=
    originalGaussFrameField_normal_root_germ F c Y a (m-1) (by omega) hroot
  have hX : originalNormalLift b 0 = 0 := originalGaussFrameField_pullback_lift_zero c Y a
  have hkG : fderiv ℝ G (originalNormalLift b 0) ![1,0,0] ≠ 0 := by
    change fderiv ℝ (originalNormalPhase J (m-1)) (originalNormalLift b 0) ![1,0,0] ≠ 0
    rw [originalNormalPhase_dx,show m-1+1=m by omega,hX]
    exact (originalGaussFrameField_normal_at_origin F c Y a m (by omega)).symm ▸ hk
  have hG : ContDiffAt ℝ 2 G (originalNormalLift b 0) :=
    (originalNormalPhase_contDiff J (m-1) 2).contDiffAt
  have hZ := originalGaussNormalGradient_eq G b 0 ![0,1]
    (hG.differentiableAt (by norm_num)) (hb.differentiableAt (by norm_num)) hbRoot hkG
  have hZ' : originalGaussNormalGradient G 0 ![0,1] = originalGaussCz b 0 := by
    rwa [hX] at hZ
  have hR' : originalGaussR b 0 = originalGaussR c v := by
    rw [originalGaussGraphPullback_R c g 0 (hv.symm ▸ hc),hv]
  have hS' : originalGaussS b 0 = 0 := by
    rw [originalGaussGraphPullback_S c g 0 (hv.symm ▸ hc),hv]
    change (-originalGaussS c v / originalGaussR c v)*originalGaussR c v +
      originalGaussS c v = 0
    field_simp [hr]
  have hT' : originalGaussT b 0 = (originalGaussGraphHessian c v).det / originalGaussR c v := by
    simpa only [b, g, ← originalGaussFrozenGraph_eq_frame_pullback c Y a hslope] using
      originalGaussFrozenGraph_T c v hc hr
  have hZ'' : originalGaussCz b 0 = 0 := by
    rw [originalGaussGraphPullback_Cz c g 0 (hv.symm ▸ hc.differentiableAt (by norm_num)),hv]
    change g 3*originalGaussCy c v + originalGaussCz c v -
      (originalGaussCz c v + g 3*a 0) = 0
    rw [show originalGaussCy c v = a 0 from hslope]
    ring
  have hH (u w : OriginalGaussPlane) :
      originalGaussNormalHessian G 0 u w = fderiv ℝ (fderiv ℝ b) 0 w u := by
    have he := originalGaussNormalHessian_eq G b 0 u w hG hb hbRoot hkG
    rwa [hX] at he
  have hDir (u w : OriginalGaussPlane) :
      fderiv ℝ (fun t => (fderiv ℝ b t) u) 0 w = fderiv ℝ (fderiv ℝ b) 0 w u := by
    have hd := ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    rw [(hd.clm_apply (hasFDerivAt_const u (0 : OriginalGaussPlane))).fderiv]
    simp
  have hRR : originalGaussNormalHessian G 0 ![1,0] ![1,0] = originalGaussR b 0 := by
    rw [hH,← hDir]
    rfl
  have hRS : originalGaussNormalHessian G 0 ![1,0] ![0,1] = originalGaussS b 0 := by
    rw [hH,← hDir]
    rfl
  have hTT : originalGaussNormalHessian G 0 ![0,1] ![0,1] = originalGaussT b 0 := by
    rw [hH,← hDir]
    rfl
  refine ⟨hZ'.trans hZ'',hRS.trans hS',hRR.trans hR',?_⟩
  change originalGaussReadoutHessianDet G 0 = _
  unfold originalGaussReadoutHessianDet
  rw [hRR,hTT,hRS,hS',zero_mul,sub_zero,hR',hT']
  field_simp [hr]
  rfl

private theorem gaussProduct_variation (x y z w H B : ℝ)
    (hx : |x| ≤ H) (hw : |w| ≤ H) (hyz : |y-w| ≤ B) (hxz : |x-z| ≤ B) :
    |x*y-z*w| ≤ 2*H*B := by
  have hH := (abs_nonneg x).trans hx
  have hB := (abs_nonneg (y-w)).trans hyz
  rw [show x*y-z*w = x*(y-w)+(x-z)*w by ring]
  calc
    _ ≤ |x*(y-w)|+|(x-z)*w| := abs_add _ _
    _ ≤ H*B+B*H := by rw [abs_mul,abs_mul]; gcongr
    _ = 2*H*B := by ring

private theorem gauss_abs_small_preserves_sign (x y ε : ℝ) (hε : 0 < ε)
    (hy : 2*ε ≤ |y|) (hxy : |x-y| ≤ ε) :
    ε ≤ |x| ∧ 0 < x*y := by
  have hsum : |y| ≤ |x-y|+|x| := by
    simpa only [abs_sub_comm x y,sub_add_cancel] using abs_add (y-x) x
  refine ⟨by linarith only [hsum,hy,hxy],?_⟩
  rcases le_or_gt 0 y with hn|hn
  · rw [abs_of_nonneg hn] at hy
    exact mul_pos (by linarith [neg_abs_le (x-y)]) (by linarith)
  · rw [abs_of_neg hn] at hy
    exact mul_pos_of_neg_of_neg (by linarith [le_abs_self (x-y)]) hn

/-- Additive curvature, determinant and actual frame bounds at the
lifted points. All comparisons use the same fixed normalized phase;
the initial tangential and determinant signs are unrestricted. -/
theorem originalGauss_actual_tangential_frame_variation (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : CoefficientSpace k) (n : ℕ), n+3 ≤ k →
      ∀ H K : ℝ, 1 ≤ H → 1 ≤ K → coefficientEuclideanNorm F ≤ H →
      ∀ a w : OriginalGaussPlane, ‖a‖ ≤ 1 → ‖w‖ ≤ 1 →
      let x : PhysicalSpace := ![w 0,w 1,a 1]
      let G := originalNormalPhase F n
      let R := fun t => originalGaussNormalHessian G t ![1,0] ![1,0]
      let D := originalGaussReadoutHessianDet G
      originalNormalPhase F (n+1) x ≠ 0 → originalNormalPhase F (n+1) 0 ≠ 0 →
      |(originalNormalPhase F (n+1) x)⁻¹| ≤ K → |(originalNormalPhase F (n+1) 0)⁻¹| ≤ K →
      originalGaussNormalGradient G 0 ![0,1] = 0 →
      originalGaussNormalHessian G 0 ![1,0] ![0,1] = 0 →
      let M := C*H
      let V := 50*M^8*K^10
      let Q := 5*M^4*K^4
      let S := max ‖a‖ ‖w‖
      |R x-R 0| ≤ V*S ∧ |D x-D 0| ≤ 4*Q*V*S ∧
      ∀ e : ℝ, 0 < e → 2*e ≤ |R 0| → 2*e ≤ |D 0| → 4*Q*V*S ≤ e →
        e ≤ |R x| ∧ 0 < R x*R 0 ∧ e ≤ |D x| ∧ 0 < D x*D 0 ∧
        ‖originalGaussLiftFrame (n := n) F a w‖ ≤
          (1+2*M^2*K^2+V/e)*S := by
  obtain ⟨C,hC,hrational⟩ := originalGauss_actual_graph_jet_variation k
  refine ⟨C,hC,?_⟩
  intro F n hn H K hH hK hF a w ha hw x G R D hx₀ h0₀ hxInv h0Inv hyz0 hmix0 M V Q S
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC hH
  have hQ : 1 ≤ Q := by
    have hm' : 1 ≤ M^4 := one_le_pow₀ hM
    have hk' : 1 ≤ K^4 := one_le_pow₀ hK
    have h := one_le_mul_of_one_le_of_one_le hm' hk'
    change 1 ≤ 5*M^4*K^4
    nlinarith only [h]
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hS : 0 ≤ S := le_trans (norm_nonneg _) (le_max_left _ _)
  have hxS : ‖x‖ ≤ S := by
    apply (pi_norm_le_iff_of_nonneg hS).mpr
    have hwa (i : Fin 2) : ‖w i‖ ≤ S := (norm_le_pi_norm w i).trans (le_max_right _ _)
    have haa (i : Fin 2) : ‖a i‖ ≤ S := (norm_le_pi_norm a i).trans (le_max_left _ _)
    intro i
    fin_cases i
    · exact hwa 0
    · exact hwa 1
    · exact haa 1
  have hxBound : x ∈ closedBall (0 : PhysicalSpace) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact hxS.trans (max_le ha hw)
  have hf u v (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :=
    hrational F n hn H K hH hK hF x hxBound 0 (by simp) hx₀ h0₀ hxInv h0Inv u v hu hv
  have he : ‖(![1,0] : OriginalGaussPlane)‖ ≤ 1 := (originalGauss_basis_norm 0).le
  have hf' : ‖(![0,1] : OriginalGaussPlane)‖ ≤ 1 := (originalGauss_basis_norm 1).le
  obtain ⟨_,h11x,h110,h11d⟩ := hf ![1,0] ![1,0] he he
  obtain ⟨hzD,h12x,h120,h12d⟩ := hf ![0,1] ![1,0] hf' he
  obtain ⟨_,h21x,h210,h21d⟩ := hf ![1,0] ![0,1] he hf'
  obtain ⟨_,h22x,h220,h22d⟩ := hf ![0,1] ![0,1] hf' hf'
  have hR : |R x-R 0| ≤ V*S := by
    rw [sub_zero] at h11d
    exact h11d.trans (mul_le_mul_of_nonneg_left hxS hV)
  have hdet : |D x-D 0| ≤ 4*Q*V*S := by
    rw [sub_zero] at h12d h21d h22d h11d
    let f u v t := originalGaussNormalHessian G t u v
    have h₁ : |f ![1,0] ![1,0] x*f ![0,1] ![0,1] x -
        f ![1,0] ![1,0] 0*f ![0,1] ![0,1] 0| ≤ 2*Q*(V*‖x‖) :=
      gaussProduct_variation _ _ _ _ Q (V*‖x‖) h11x h220 h22d h11d
    have h₂ : |f ![1,0] ![0,1] x*f ![0,1] ![1,0] x -
        f ![1,0] ![0,1] 0*f ![0,1] ![1,0] 0| ≤ 2*Q*(V*‖x‖) :=
      gaussProduct_variation _ _ _ _ Q (V*‖x‖) h21x h120 h12d h21d
    change |(f ![1,0] ![1,0] x*f ![0,1] ![0,1] x -
      f ![1,0] ![0,1] x*f ![0,1] ![1,0] x) -
      (f ![1,0] ![1,0] 0*f ![0,1] ![0,1] 0 -
      f ![1,0] ![0,1] 0*f ![0,1] ![1,0] 0)| ≤ _
    have heq (u v w z : ℝ) : (u-v)-(w-z)=(u-w)-(v-z) := by ring
    rw [heq]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ 2*Q*(V*‖x‖)+2*Q*(V*‖x‖) := add_le_add h₁ h₂
      _ = 4*Q*V*‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxS (by positivity)
  refine ⟨hR,hdet,?_⟩
  intro e he₀ hstart hstartD hsmall
  have hQ' : 1 ≤ 4*Q := by linarith
  have hRsmall : V*S ≤ e := by
    apply le_trans _ hsmall
    have h := le_mul_of_one_le_left (show 0 ≤ V*S from mul_nonneg hV hS) hQ'
    rwa [← mul_assoc] at h
  obtain ⟨hr,hrSign⟩ := gauss_abs_small_preserves_sign (R x) (R 0) e he₀ hstart (hR.trans hRsmall)
  obtain ⟨hd,hdSign⟩ := gauss_abs_small_preserves_sign (D x) (D 0) e he₀ hstartD (hdet.trans hsmall)
  refine ⟨hr,hrSign,hd,hdSign,?_⟩
  let s := originalGaussNormalHessian G x ![1,0] ![0,1]
  let d := -s/R x
  let q := originalGaussNormalGradient G x ![0,1]
  have hq : |q| ≤ 2*M^2*K^2*S := by
    rw [hyz0,sub_zero,sub_zero] at hzD
    exact hzD.trans (mul_le_mul_of_nonneg_left hxS (by positivity))
  have hs : |s| ≤ V*S := by
    rw [hmix0,sub_zero,sub_zero] at h21d
    exact h21d.trans (mul_le_mul_of_nonneg_left hxS hV)
  have hd' : |d| ≤ V/e*S := by
    rw [show d = -s/R x from rfl,abs_div,abs_neg]
    exact (div_le_div₀ (mul_nonneg hV hS) hs he₀ hr).trans_eq (by ring)
  have hlim : S ≤ (1+2*M^2*K^2+V/e)*S := by
    have hnonneg : 0 ≤ (2 : ℝ)*M^2*K^2 := by positivity
    exact le_mul_of_one_le_left hS (by linarith only [hnonneg,div_nonneg hV he₀.le])
  have hA0 : |a 0| ≤ S := (norm_le_pi_norm a (0 : Fin 2)).trans (le_max_left _ _)
  have hA1 : |a 1| ≤ S := (norm_le_pi_norm a (1 : Fin 2)).trans (le_max_left _ _)
  have hW0 : |w 0| ≤ S := (norm_le_pi_norm w (0 : Fin 2)).trans (le_max_right _ _)
  have hW1 : |w 1| ≤ S := (norm_le_pi_norm w (1 : Fin 2)).trans (le_max_right _ _)
  have hDmul : |d*a 0| ≤ V/e*S := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm a 0).trans ha) (abs_nonneg _)).trans
      (by rwa [mul_one])
  change ‖originalGaussNormalFrame (a 0) (a 1) (w 0) (w 1) q d‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (hS.trans hlim)).mpr
  intro i
  fin_cases i
  · exact hA0.trans hlim
  · change |q+d*a 0| ≤ _
    linarith only [(abs_add q (d*a 0)).trans (add_le_add hq hDmul), hS]
  · exact hW0.trans hlim
  · change |d| ≤ _
    linarith only [hd', hS, show 0 ≤ 2*M^2*K^2*S by positivity]
  · exact hW1.trans hlim
  · exact hA1.trans hlim

end PaperI
