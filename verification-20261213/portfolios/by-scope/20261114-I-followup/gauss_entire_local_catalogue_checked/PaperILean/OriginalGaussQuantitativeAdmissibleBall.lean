import PaperILean.OriginalGaussLiftRootRegularity

/-! The starting actual lift on the selected Gauss sheet supplies an
inverse-polynomial open disk of the same regular actual branch. No outer
window is imposed on the branch before constructing the disk. -/
noncomputable section
namespace PaperI
open Set Filter Metric
open scoped Topology Matrix

def originalGaussConditioningRadius (η ncap Jet Tang Def ε : ℝ) : ℝ :=
  min η ((min (min 1 (ncap/Jet)) (min (Tang/Jet) (ε/Def))) / Jet)

theorem originalGauss_conditioning_radius_bounds (η ncap Jet Tang Def ε : ℝ)
    (hη : 0 < η) (hn : 0 < ncap) (hJ : 0 < Jet) (hT : 0 < Tang) (hD : 0 < Def) (hε : 0 < ε) :
    let R := originalGaussConditioningRadius η ncap Jet Tang Def ε
    0 < R ∧ R ≤ η ∧ Jet*R ≤ 1 ∧ Jet*(Jet*R) ≤ ncap ∧
      Jet*(Jet*R) ≤ Tang ∧ Def*(Jet*R) ≤ ε := by
  dsimp only [originalGaussConditioningRadius]
  let r := min (min 1 (ncap/Jet)) (min (Tang/Jet) (ε/Def))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ ncap/Jet := (min_le_left _ _).trans (min_le_right _ _)
  have hr₃ : r ≤ Tang/Jet := (min_le_right _ _).trans (min_le_left _ _)
  have hr₄ : r ≤ ε/Def := (min_le_right _ _).trans (min_le_right _ _)
  have hR : Jet*min η (r/Jet) ≤ r := by
    rw [← le_div_iff₀' hJ]
    exact min_le_right _ _
  exact ⟨lt_min hη (div_pos hr hJ),min_le_left _ _,hR.trans hr₁,
    (le_div_iff₀' hJ).mp (hR.trans hr₂),
    (le_div_iff₀' hJ).mp (hR.trans hr₃),
    (le_div_iff₀' hD).mp (hR.trans hr₄)⟩

/-- A single quantitative radius for one actual selected branch. The
starting conditions are complete coefficient control and the three scalar
pivots with additive margins. The moved branch and its exact frame are
outputs. -/
theorem originalGauss_quantitative_admissible_root_ball (k : ℕ) :
    ∃ C L : ℝ, 1 ≤ C ∧ 1 ≤ L ∧
      ∀ (m : ℕ), 2 ≤ m → m ≤ k/2 →
      ∀ (F : CoefficientSpace k) (c Y : OriginalGaussPlane → ℝ)
        (a : OriginalGaussPlane) (H K margin ε : ℝ),
      1 ≤ H → 1 ≤ K → 0 < margin → 0 < ε →
      ContDiffAt ℝ 2 c ![Y a,a 1] →
      (∀ᶠ t in 𝓝 (![Y a,a 1] : OriginalGaussPlane),
        originalNormalPhase F (m-1) (originalNormalLift c t) = 0) →
      originalGaussCy c ![Y a,a 1] = a 0 →
      let u := ![Y a,a 1]
      let g := originalGaussFrameField c Y a
      let J := originalUpperCoefficientPullback F g
      let κ := originalNormalPhase F m (originalNormalLift c u)
      let r := originalGaussR c u
      let Δ := (originalGaussGraphHessian c u).det
      coefficientEuclideanNorm J ≤ H → K⁻¹ ≤ |κ| → K⁻¹ ≤ |r| →
      K⁻¹ ≤ |Δ| →
      let B := 2*K^3*C*H
      let E := C*H
      let ρ := 1/(4*B*E)
      let η := ρ/(4*B*E)
      let A := L*H
      let V := 50*A^8*(2*K)^10
      let Q := 5*A^4*(2*K)^4
      let W := 1+2*A^2*(2*K)^2+V*(2*K)
      let J₀ := 1+L*H+4*Q*V+2*B*E
      let R := originalGaussConditioningRadius η (min margin ((4*K)⁻¹))
        J₀ (min margin ((2*K)⁻¹)) W ε
      0 < R ∧ ∃ b : OriginalGaussPlane → OriginalGaussPlane, b 0 = 0 ∧
        ContinuousOn b (ball 0 R) ∧
        (∀ q ∈ ball (0 : OriginalGaussPlane) R, let z := (![b q 0,b q 1,q 1] : PhysicalSpace)
          let w := originalGaussRootTransport g q (b q)
          let G := originalNormalPhase J (m-1)
          originalGaussParameterEquations J (m-1) (q,b q) = 0 ∧
          b q ∈ closedBall 0 ρ ∧
          w ∈ originalGaussRegularRootSet F (m-1) ((a+q) 0) ((a+q) 1) ∧
          originalGaussLiftFrame (n := m-1) F (a+q) w =
            originalUpperAffineComp g (originalGaussLiftFrame (n := m-1) J q (b q)) ∧
          ‖originalGaussLiftFrame (n := m-1) J q (b q)‖ ≤ ε ∧
          |originalNormalPhase J m z-κ| ≤ margin ∧
          |originalGaussNormalHessian G z ![1,0] ![1,0]-r| ≤ margin ∧
          |originalGaussReadoutHessianDet G z-Δ| ≤ margin ∧
          0 < originalNormalPhase J m z*κ ∧
          0 < originalGaussNormalHessian G z ![1,0] ![1,0]*r ∧
          0 < originalGaussReadoutHessianDet G z*Δ) ∧
        (∀ q ∈ ball (0 : OriginalGaussPlane) R, ∀ w ∈ closedBall (0 : OriginalGaussPlane) ρ,
          originalGaussParameterEquations J (m-1) (q,w) = 0 → w = b q) ∧
        let b₀ := fun q => originalGaussRootTransport g (q-a) (b (q-a))
        b₀ a = ![c ![Y a,a 1],Y a] ∧ ContinuousOn b₀ (ball a R) := by
  classical
  obtain ⟨C,hC,hRoot⟩ := originalGauss_actual_affine_root_continuation k
  obtain ⟨L₁,hL₁,hTan⟩ := originalGauss_actual_tangential_frame_variation k
  choose N hN hNormal using fun n : {n : Fin (k+1) // n.val+2 ≤ k} =>
    originalGauss_normal_pivot_lipschitz k n.val.val n.property
  let L₂ := (Finset.univ : Finset (Option {n : Fin (k+1) // n.val+2 ≤ k})).sup'
    (show (Finset.univ : Finset (Option {n : Fin (k+1) // n.val+2 ≤ k})).Nonempty
      from ⟨none,Finset.mem_univ _⟩) (fun i => i.elim 1 N)
  let L := max L₁ L₂
  have hL : 1 ≤ L := hL₁.trans (le_max_left _ _)
  refine ⟨C,L,hC,hL,?_⟩
  intro m hm hmk F c Y a H K margin ε hH hK hmargin hε hc hroot hslope u g J κ r Δ hJ hκ hR hΔ
    B E ρ η A V Q W J₀ R
  have hK₀ : 0 < K := by linarith
  have hInv := inv_pos.mpr hK₀
  have hk₀ : κ ≠ 0 := abs_pos.mp (hInv.trans_le hκ)
  have hr₀ : r ≠ 0 := abs_pos.mp (hInv.trans_le hR)
  have hki : |κ⁻¹| ≤ K := by
    rw [abs_inv]
    exact (inv_le_comm₀ (abs_pos.mpr hk₀) hK₀).mpr hκ
  have hri : |r⁻¹| ≤ K := by
    rw [abs_inv]
    exact (inv_le_comm₀ (abs_pos.mpr hr₀) hK₀).mpr hR
  obtain ⟨b,hb₀,hb,hQ,huni,htop,hcont⟩ :=
    hRoot m hm hmk F c Y a H K hH hK hc hroot hslope hk₀ hr₀ hki hri hJ
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hη : 0 < η := by dsimp [η,ρ]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hQpos : 0 ≤ Q := by dsimp [Q]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hJ₀ : 0 < J₀ := by dsimp [J₀]; positivity
  have hLH : 0 ≤ L*H := by positivity
  have hJ₁ : 1 ≤ J₀ := by
    dsimp only [J₀]
    nlinarith only [hLH,mul_nonneg hQpos hV,mul_nonneg hB.le hE.le]
  have hJ_A : L*H ≤ J₀ := by dsimp [J₀]; nlinarith only [mul_nonneg hQpos hV,mul_nonneg hB.le hE.le]
  have hJ_T : 4*Q*V ≤ J₀ := by dsimp only [J₀]; nlinarith only [hLH,mul_nonneg hB.le hE.le]
  have hJ_B : 2*B*E ≤ J₀ := by dsimp only [J₀]; nlinarith only [hLH,mul_nonneg hQpos hV]
  obtain ⟨hRpos,hRη,hRu,hRN,hRT,hRW⟩ := originalGauss_conditioning_radius_bounds η
    (min margin ((4*K)⁻¹)) J₀ (min margin ((2*K)⁻¹)) W ε hη
    (lt_min hmargin (by positivity)) hJ₀ (lt_min hmargin (by positivity)) hW hε
  have hsubset : ball (0 : OriginalGaussPlane) R ⊆ ball 0 η := ball_subset_ball hRη
  have htrans (q : OriginalGaussPlane) : originalGaussParameterTranslate g q = a+q := by
    rw [originalGaussParameterTranslate_eq_add,show (![g 0,g 5] : OriginalGaussPlane) = a by
      ext i
      fin_cases i <;> rfl,add_comm]
  have hnormal₀ : originalNormalPhase J m 0 = κ :=
    originalGaussFrameField_normal_at_origin F c Y a m (by omega)
  obtain ⟨hGrad₀,hHess₀,hR₀,hDet₀⟩ :=
    originalGauss_readout_normalized_at_origin F hm c Y a hc hroot hslope hk₀ hr₀
  have hm₁ : m - 1 + 1 = m := by omega
  have hm₃ : m - 1 + 3 ≤ k := by omega
  let i : {n : Fin (k+1) // n.val+2 ≤ k} :=
    ⟨⟨m-1,by omega⟩,by change m-1+2≤k; omega⟩
  have hNL : N i ≤ L := by
    have h := (Finset.le_sup' (f := fun i' : Option {n : Fin (k+1) // n.val+2 ≤ k} =>
      i'.elim 1 N) (Finset.mem_univ (some i))).trans (le_max_right L₁ L₂)
    exact h
  have hHL : 1 ≤ H*L/L₁ := by
    apply (le_div_iff₀ (by linarith : 0 < L₁)).mpr
    rw [one_mul]
    exact (le_max_left _ _ : L₁ ≤ L).trans (le_mul_of_one_le_left (by positivity) hH)
  have hJJ : coefficientEuclideanNorm J ≤ H*L/L₁ := by
    apply hJ.trans
    apply (le_div_iff₀ (by linarith : 0 < L₁)).mpr
    gcongr
    exact le_max_left _ _
  have hML : L₁*(H*L/L₁) = A := by
    dsimp [A]
    field_simp
    ring
  refine ⟨hRpos,b,hb₀,hb.mono hsubset,?_,?_,htop,hcont.mono (ball_subset_ball hRη)⟩
  · intro q hq z w G
    obtain ⟨hzero,hbq,hdisc⟩ := hQ q (hsubset hq)
    have hzero' : originalGaussParameterEquations J (m-1) (q,b q) = 0 := by
      rw [originalGauss_equations_fixed_frame F (by omega),htrans]
      exact hzero
    have hqR : ‖q‖ ≤ R := by simpa only [mem_ball,dist_zero_right] using (mem_ball.mp hq).le
    let S := max ‖q‖ ‖b q‖
    have hSR : S ≤ J₀*R := by
      refine max_le ?_ ?_
      · exact hqR.trans (le_mul_of_one_le_left hRpos.le hJ₁)
      · exact hbq.trans (mul_le_mul hJ_B hqR (norm_nonneg _) hJ₀.le)
    have hS1 := hSR.trans hRu
    have hzS : ‖z‖ ≤ S := by
      apply (pi_norm_le_iff_of_nonneg ((norm_nonneg q).trans (le_max_left _ _))).mpr
      have h₀ (j : Fin 2) : ‖b q j‖ ≤ S := (norm_le_pi_norm (b q) j).trans (le_max_right _ _)
      have h₁ : ‖q 1‖ ≤ S := (norm_le_pi_norm q 1).trans (le_max_left _ _)
      intro j
      fin_cases j
      · exact h₀ 0
      · exact h₀ 1
      · exact h₁
    have hz1 := hzS.trans hS1
    have hκchange : |originalNormalPhase J m z-κ| ≤ min margin ((4*K)⁻¹) := by
      have h := hNormal i J H hH hJ z 0 hz1 (by simp)
      change |originalNormalPhase J (m-1+1) z-originalNormalPhase J (m-1+1) 0| ≤
        N i*H*‖z-0‖ at h
      rw [hm₁,hnormal₀,sub_zero] at h
      exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hNL.trans
        (show L ≤ J₀/H from (le_div_iff₀ (by positivity : 0 < H)).mpr hJ_A)) (by positivity))
        (hzS.trans hSR) (norm_nonneg _) (by positivity)).trans (by
          have h := (div_mul_cancel₀ J₀ (by positivity : H ≠ 0))
          rwa [h]))
    have hκnew_ne : originalNormalPhase J m z ≠ 0 := by
      intro he
      have hsmall := hκchange.trans (min_le_right _ _)
      rw [he,zero_sub,abs_neg] at hsmall
      have hlt : (4*K)⁻¹ < K⁻¹ := (inv_lt_inv₀ (by positivity) hK₀).mpr (by linarith)
      exact (not_lt_of_ge (hκ.trans hsmall)) hlt
    have hκTrip : (2*K)⁻¹ ≤ |originalNormalPhase J m z| ∧
        0 < originalNormalPhase J m z*κ := by
      have ht := hκchange.trans (min_le_right _ _)
      have h2 : 2*((2*K)⁻¹) = K⁻¹ := by field_simp
      have hlt : (4*K)⁻¹ ≤ (2*K)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      have h3 := (ht.trans hlt)
      have hbnd : (2*K)⁻¹ ≤ |originalNormalPhase J m z| := by
        have ht' := abs_add (κ-originalNormalPhase J m z) (originalNormalPhase J m z)
        rw [abs_sub_comm κ,sub_add_cancel] at ht'
        linarith only [hκ,h2,ht',h3]
      refine ⟨hbnd,?_⟩
      rcases le_or_gt 0 κ with hp|hp
      · rw [abs_of_nonneg hp] at hκ
        have hpos : 0 < (2*K)⁻¹ := by positivity
        exact mul_pos (by linarith only [hκ,h2,h3,neg_abs_le (originalNormalPhase J m z-κ),hpos])
          (hInv.trans_le hκ)
      · rw [abs_of_neg hp] at hκ
        have hpos : 0 < (2*K)⁻¹ := by positivity
        exact mul_pos_of_neg_of_neg
          (by linarith only [hκ,h2,h3,le_abs_self (originalNormalPhase J m z-κ),hpos]) hp
    have hκzinv : |(originalNormalPhase J m z)⁻¹| ≤ 2*K := by
      rw [abs_inv]
      exact (inv_le_comm₀ (abs_pos.mpr hκnew_ne) (by positivity)).mpr hκTrip.1
    have hκ0inv : |(originalNormalPhase J m 0)⁻¹| ≤ 2*K := by
      rw [hnormal₀]
      exact hki.trans (by linarith)
    have hTK : 1 ≤ 2*K := by linarith
    have hTanAt := hTan J (m-1) hm₃ (H*L/L₁) (2*K) hHL hTK hJJ q (b q)
      ((le_max_left _ _).trans hS1) ((le_max_right _ _).trans hS1)
    simp only [hm₁,hML] at hTanAt
    obtain ⟨hrv,hdv,hframe⟩ := hTanAt hκnew_ne (hnormal₀.symm ▸ hk₀) hκzinv hκ0inv hGrad₀ hHess₀
    change originalGaussNormalHessian (originalNormalPhase J (m-1)) 0 ![1,0] ![1,0] = r at hR₀
    change originalGaussReadoutHessianDet (originalNormalPhase J (m-1)) 0 = Δ at hDet₀
    rw [hR₀] at hrv hframe
    rw [hDet₀] at hdv hframe
    have hDs : 4*Q*V*S ≤ min margin ((2*K)⁻¹) :=
      (mul_le_mul hJ_T hSR ((norm_nonneg q).trans (le_max_left _ _)) hJ₀.le).trans hRT
    have heq : 2*((2*K)⁻¹) = K⁻¹ := by field_simp
    obtain ⟨hrr,hRsign,hdd,hDsign,hnear⟩ :=
      hframe ((2*K)⁻¹) (by positivity) (heq.symm ▸ hR) (heq.symm ▸ hΔ)
        (hDs.trans (min_le_right _ _))
    rw [div_inv_eq_mul] at hnear
    have hrf : ‖originalGaussLiftFrame (n := m-1) J q (b q)‖ ≤ ε :=
      hnear.trans ((mul_le_mul_of_nonneg_left hSR hW.le).trans hRW)
    have hdisk : b q ∈ closedBall 0 ρ := by
      rw [mem_closedBall,dist_zero_right]
      have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
      exact hdisc.trans (by linarith only [hρ])
    have hp : originalNormalPhase F ((m-1)+1)
        (originalUpperAffineEval g ![b q 0,b q 1,q 1]) ≠ 0 := by
      rw [← originalUpperCoefficientPullback_normal F g ((m-1)+1) (by omega),hm₁]
      exact hκnew_ne
    have ht : originalGaussParameterEquations F (m-1)
        (originalGaussParameterTranslate g q,originalGaussRootTransport g q (b q)) = 0 := by
      rw [htrans]
      exact hzero
    have hRz : originalGaussNormalHessian G z ![1,0] ![1,0] ≠ 0 :=
      abs_pos.mp ((by positivity : 0 < (2*K)⁻¹).trans_le hrr)
    have ha' := originalGauss_readout_covariance F (n := m-1) (by omega) g q (b q) ht hp hRz
    dsimp only at ha'
    rw [htrans] at ha'
    have hrv' : |originalGaussNormalHessian G z ![1,0] ![1,0]-r| ≤ margin := by
      refine hrv.trans ?_
      have h := mul_le_mul_of_nonneg_right (show V ≤ 4*Q*V by
        apply le_mul_of_one_le_left hV
        dsimp [Q]
        have hm1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hL hH
        nlinarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) hm1)
          (one_le_pow₀ (n := 4) hTK)]) ((norm_nonneg q).trans (le_max_left _ _) : 0 ≤ S)
      exact (h.trans hDs).trans (min_le_left _ _)
    exact ⟨hzero',hdisk,ha'.1,ha'.2,hrf,hκchange.trans (min_le_left _ _),hrv',
      hdv.trans (hDs.trans (min_le_left _ _)),hκTrip.2,hRsign,hDsign⟩
  · intro q hq w hw hzero
    apply huni q (hsubset hq) w hw
    rwa [originalGauss_equations_fixed_frame F (by omega),htrans] at hzero

end PaperI
