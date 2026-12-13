import PaperILean.OriginalModelBoxOuterWindows

/-! Whole source endpoint for I874–885, with the prechosen polynomial outer
windows of I845–859 and I903. The two general analytic facts are explicit
theorem parameters. -/

noncomputable section
namespace PaperI
open Matrix Set Metric
open scoped Matrix.L2OpNorm

def originalModelBoxComplexX (r B γ : ℝ) (b : OriginalComplexNullParameters → ℂ)
    (p : OriginalComplexNullParameters) : ℂ :=
  originalNullModelCenter (r : ℂ) (B : ℂ) (γ : ℂ) p.1 p.2 + b p

def originalModelBoxComplexD (γ : ℝ) (d : OriginalComplexNullParameters → ℂ)
    (p : OriginalComplexNullParameters) : ℂ := (γ : ℂ)*p.2+d p

def originalModelBoxThreshold (k n : ℕ) (Ca Cp Cc H M τ : ℝ) : ℝ :=
  let L := originalModelBoxNormalBound k n H M
  let Eb := Ca*(2*H*L)
  let Ed := Ca*(H*(1+H)*Eb)
  let E := 2*Eb+Ed
  let U := originalModelBoxCoefficientFactor k Cp H M+Cc*E*H
  min (originalModelBoxNormalRadius H L/(4*H*L))
    (min (originalModelBoxSlopeRadius H/(4*H*(1+H)*Eb))
      (min (1/E) (τ/U)))

def originalModelBoxJacobianPair (γ t d : ℝ) : Prop :=
  originalNullCoframe γ t d * originalNullCoframeInverse γ t d = 1 ∧
  originalNullCoframeInverse γ t d * originalNullCoframe γ t d = 1 ∧
  ‖originalNullCoframe γ t d‖ ≤ 2 ∧ ‖originalNullCoframeInverse γ t d‖ ≤ 2

private theorem modelBox_l2_opNorm_le_hs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ matrixFullHSNorm A := by
  change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (matrixFullHSNorm_nonneg _)
  intro x
  let v : Fin n → ℝ := (WithLp.equiv 2 (Fin n → ℝ)) x
  have hx : (WithLp.equiv 2 (Fin n → ℝ)).symm v = x := (WithLp.equiv 2 _).symm_apply_apply x
  rw [← hx, Matrix.toEuclideanCLM_piLp_equiv_symm, Matrix.toLin'_apply]
  change ‖(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (A *ᵥ v)‖ ≤
    matrixFullHSNorm A * ‖(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm v‖
  rw [← coordinateL2Norm_eq_norm, ← coordinateL2Norm_eq_norm]
  apply (sq_le_sq₀ (coordinateL2Norm_nonneg _) (mul_nonneg (matrixFullHSNorm_nonneg _) (coordinateL2Norm_nonneg _))).mp
  simp only [coordinateL2Norm_sq, mul_pow, matrixFullHSNorm_sq, Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ i, (∑ j, (A i j)^2) * (∑ j, (v j)^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v)
    _ = _ := by rw [Finset.sum_mul]

theorem originalModelBox_coframe (γ t d : ℝ) (h : |d-γ*t| ≤ 1) :
    originalModelBoxJacobianPair γ t d := by
  obtain ⟨hl,hr⟩ := originalNullCoframe_inverse γ t d
  have h' : |γ*t-d| ≤ 1 := by simpa only [abs_sub_comm] using h
  refine ⟨hl,hr,?_,?_⟩
  · apply (modelBox_l2_opNorm_le_hs _).trans
    apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (by norm_num : 0 ≤ (2:ℝ))).mp
    rw [matrixFullHSNorm_sq]
    simp [originalNullCoframe, Fin.sum_univ_two]
    have hh := ((sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))).mpr h')
    rw [sq_abs] at hh
    linarith
  · apply (modelBox_l2_opNorm_le_hs _).trans
    apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (by norm_num : 0 ≤ (2:ℝ))).mp
    rw [matrixFullHSNorm_sq]
    simp [originalNullCoframeInverse, Fin.sum_univ_two]
    have hh := ((sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))).mpr h)
    rw [sq_abs] at hh
    linarith

structure OriginalModelBoxResult {k : ℕ} (F F₀ : CoefficientSpace k) (n N : ℕ)
    (r B γ H M δ Ca Cp τ : ℝ) (q : PhysicalSpace) (Bphys : PositiveFrame)
    (e : Fin 3 → ℝ) (a : ℝ) (b d : OriginalComplexNullParameters → ℂ) : Prop where
  analytic_normal : AnalyticOnNhd ℂ (originalModelBoxComplexX r B γ b) (ball 0 (20*M))
  analytic_slope : AnalyticOnNhd ℂ (originalModelBoxComplexD γ d) (ball 0 (20*M))
  normal_analytic_middle : AnalyticOnNhd ℂ b (ball 0 (originalModelBoxMiddleRadius M))
  normal_slope_on_neighborhood :
    ∀ p ∈ ball 0 (originalModelBoxMiddleRadius M),
      originalModelBoxNormalEquation F n r B γ (p,b p) = 0 ∧
      1/(2*H) ≤ ‖originalModelBoxNormalEquation F (n+1) r B γ (p,b p)‖ ∧
      ‖b p‖ < originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H M) ∧
      (∀ w : ℂ, ‖w‖ ≤ originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H M) →
        originalModelBoxNormalEquation F n r B γ (p,w) = 0 → w = b p) ∧
      originalModelBoxSlopeEquation b r B γ (p,d p) = 0 ∧
      1/H ≤ ‖deriv (fun w => originalModelBoxSlopeEquation b r B γ (p,w)) (d p)‖ ∧
      ‖d p‖ < originalModelBoxSlopeRadius H ∧
      (∀ w : ℂ, ‖w‖ ≤ originalModelBoxSlopeRadius H →
        originalModelBoxSlopeEquation b r B γ (p,w) = 0 → w = d p)
  normal_slope_deviation :
    let L := originalModelBoxNormalBound k n H M
    let E := Ca*(2*H*L)
    let D := Ca*(H*(1+H)*E)
    ∀ p ∈ closedBall 0 (20*M), ∀ j ≤ max N 2,
      ‖iteratedFDeriv ℂ j b p‖ ≤ E*δ ∧ ‖iteratedFDeriv ℂ j d p‖ ≤ D*δ
  real_sheet_coframe_admissibility : ∀ p ∈ closedBall (0 : OriginalRealNullParameters) (20*M),
    let g := originalModelBoxActualFrame r B γ b d p
    let v := originalNullModelParameters γ p
    let c := originalNullCartesianGraph r B γ b
    let dF := γ*p.2+originalNullRealRestriction d p
    (originalNullRealRestriction b p : ℂ) = b (originalNullRealEmbedding p) ∧
    (originalNullRealRestriction d p : ℂ) = d (originalNullRealEmbedding p) ∧
    originalNormalPhase F n ![c v,v.1,v.2] = 0 ∧
    1/(2*H) ≤ |originalNormalPhase F (n+1) ![c v,v.1,v.2]| ∧
    originalNullRealDt (originalNullRealDt c) v + 2*dF*originalNullRealDt (originalNullRealDs c) v +
      dF^2*originalNullRealDs (originalNullRealDs c) v = 0 ∧
    originalModelBoxJacobianPair γ p.2 dF ∧
    coefficientEuclideanNorm (originalUpperCoefficientPullback F g-F₀) ≤ τ ∧
    coefficientEuclideanNorm (originalUpperCoefficientPullback F g) ≤ coefficientEuclideanNorm F₀+τ ∧
    originalModelBoxOuterPhysicalCondition q Bphys e F g H M Cp a

theorem originalModelBoxTheorem (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (k m N : ℕ) :
    ∃ Ca Cp Cc : ℝ, 1 ≤ Ca ∧ 1 ≤ Cp ∧ 1 ≤ Cc ∧
      ∀ (F F₀ : CoefficientSpace k) (f : ℝ → ℝ) (r B γ lam mu K H M δ τ a : ℝ)
        (q : PhysicalSpace) (Bphys : PositiveFrame) (e : Fin 3 → ℝ),
      2 ≤ m → 1 ≤ H → 0 < M → 0 < τ → 0 < a →
      r*γ = 0 → |r| ≤ H → |B| ≤ H → |γ| ≤ H → 1/H ≤ |B| →
      (∀ x, phase F₀ x = f (originalNullModelInvariant r B γ x) +
        lam*originalNullModelTangential γ x + mu*x 2 + K) →
      coefficientEuclideanNorm F₀ ≤ H → originalNormalPhase F₀ (m-1) 0 = 0 →
      1/H ≤ |originalNormalPhase F₀ m 0| →
      HasFrameSingularValues Bphys e → e 0 ≤ e 1 → e 1 ≤ e 2 →
      (∀ u : PhysicalSpace, a^2 * physicalEuclideanNorm u^2 ≤
        coefficientEuclideanNorm (directionalCoefficientMap k u F)^2 +
          physicalEuclideanNorm (Bphys.val *ᵥ u)^2) →
      let T := originalModelBoxThreshold k (m-1) Ca Cp Cc H M τ
      0 < T ∧ (coefficientEuclideanNorm (F-F₀) ≤ δ → δ ≤ T →
        ∃ b d : OriginalComplexNullParameters → ℂ,
          OriginalModelBoxResult F F₀ (m-1) N r B γ H M δ Ca Cp τ q Bphys e a b d) := by
  let n := m-1
  obtain ⟨Ca,hCa,hroots⟩ := originalModelBox_complex_roots hIFT hCauchy k n N
  obtain ⟨Cp,hCp,hpull⟩ := originalUpperCoefficient_polynomial_bound k
  obtain ⟨Cc,hCc,hclose⟩ := originalUpperCoefficientPullback_near_identity k
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro F F₀ f r B γ lam mu K H M δ τ a q Bphys e hm hH hM hτ ha hrγ hr hB hγ hB' hF₀ hF₀norm hP0 hP
    he he0 he1 hstop
  dsimp only
  let L := originalModelBoxNormalBound k n H M
  let Eb := Ca*(2*H*L)
  let Ed := Ca*(H*(1+H)*Eb)
  let E := 2*Eb+Ed
  let U := originalModelBoxCoefficientFactor k Cp H M+Cc*E*H
  have hR : 0 < originalModelBoxOuterRadius M := by unfold originalModelBoxOuterRadius; positivity
  have hL : 1 ≤ L := originalModelBoxPolynomialBound_one_le _ _ _ _ hH hR.le
  have hH0 : 0 < H := by linarith
  have hCa0 : 0 < Ca := by linarith
  have hCc0 : 0 < Cc := by linarith
  have hL0 : 0 < L := by linarith
  have hEb : 0 < Eb := by dsimp [Eb]; positivity
  have hEd : 0 < Ed := by dsimp [Ed]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hOp : 1 ≤ originalModelBoxCoefficientFactor k Cp H M :=
    originalModelBoxCoefficientFactor_one _ _ _ _ hCp hH hM.le
  have hU : 0 < U := by dsimp [U]; positivity
  have hρ : 0 < originalModelBoxNormalRadius H L := by unfold originalModelBoxNormalRadius; positivity
  have hρ' : 0 < originalModelBoxSlopeRadius H := by unfold originalModelBoxSlopeRadius; positivity
  refine ⟨?_,?_⟩
  · change 0 < min (originalModelBoxNormalRadius H L/(4*H*L))
      (min (originalModelBoxSlopeRadius H/(4*H*(1+H)*Eb)) (min (1/E) (τ/U)))
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  intro hdef hδ
  have hδ0 : 0 ≤ δ := (coefficientEuclideanNorm_nonneg _).trans hdef
  change δ ≤ min (originalModelBoxNormalRadius H L/(4*H*L))
    (min (originalModelBoxSlopeRadius H/(4*H*(1+H)*Eb)) (min (1/E) (τ/U))) at hδ
  obtain ⟨hδn,hδs,hδe,hδw⟩ := by simpa only [le_min_iff] using hδ
  have hSmallNormal : L*δ ≤ originalModelBoxNormalRadius H L/(4*H) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*H)).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 4*H*L)).mp hδn
    nlinarith only [h]
  have hSmallSlope : (1+H)*(Ca*(2*H*L*δ)) ≤ originalModelBoxSlopeRadius H/(4*H) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*H)).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 4*H*(1+H)*Eb)).mp hδs
    dsimp [Eb] at h
    nlinarith only [h]
  have hSmallCorrection : E*δ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hE).mp hδe
  have hSmallWindow : U*δ ≤ τ := by
    rw [mul_comm]
    exact (le_div_iff₀ hU).mp hδw
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnm : n+1=m := by dsimp [n]; omega
  obtain ⟨b,d,hb,hd,hroot,hjets⟩ := hroots F F₀ f r B γ lam mu K H M δ hn hH hM hrγ hr hB hγ hB' hF₀
    hF₀norm hP0 (by simpa only [hnm] using hP) hdef hSmallNormal hSmallSlope
  refine ⟨b,d,?_,?_,?_,hroot,?_,?_⟩
  · exact originalNullModelCenter_analytic _ _ _ |>.add
      (fun p hp => hb p (Metric.ball_subset_ball (by unfold originalModelBoxOuterRadius; linarith) hp))
  · exact (analyticOnNhd_const.mul analyticOnNhd_snd).add
      (fun p hp => hd p (Metric.ball_subset_ball (by unfold originalModelBoxMiddleRadius; linarith) hp))
  · exact fun p hp => hb p (Metric.ball_subset_ball
      (by unfold originalModelBoxMiddleRadius originalModelBoxOuterRadius; linarith) hp)
  · dsimp only
    intro p hp j hj
    simpa only [Eb,Ed,mul_assoc] using hjets p hp j hj
  · intro p hp
    dsimp only
    let R := originalModelBoxMiddleRadius M
    have hrbox : p ∈ ball (0 : OriginalRealNullParameters) R :=
      Metric.closedBall_subset_ball (by dsimp [R, originalModelBoxMiddleRadius]; linarith) hp
    have hpc : originalNullRealEmbedding p ∈ closedBall (0 : OriginalComplexNullParameters) (20*M) := by
      simpa only [Metric.mem_closedBall, dist_zero_right, originalNullRealEmbedding_norm] using hp
    have hpe : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R :=
      Metric.closedBall_subset_ball (by dsimp [R, originalModelBoxMiddleRadius]; linarith) hpc
    have hbR : AnalyticOnNhd ℂ b (ball 0 R) := fun q hq => hb q
      (Metric.ball_subset_ball (by dsimp [R,originalModelBoxMiddleRadius,originalModelBoxOuterRadius]; linarith) hq)
    have hbReal : ∀ q ∈ ball (0 : OriginalRealNullParameters) R, (originalNullRealRestriction b q : ℂ) =
        b (originalNullRealEmbedding q) :=
      originalNullNormalRoot_real F n b r B γ R (originalModelBoxNormalRadius H L)
        (fun q hq => ⟨(hroot q hq).2.2.1, (hroot q hq).1, (hroot q hq).2.2.2.1⟩)
    have hdReal := originalNullSlopeRoot_real b d r B γ R (originalModelBoxSlopeRadius H) hbR hbReal
      (fun q hq => ⟨(hroot q hq).2.2.2.2.2.2.1, (hroot q hq).2.2.2.2.1,
        (hroot q hq).2.2.2.2.2.2.2⟩) p hrbox
    have hb0 : ‖b (originalNullRealEmbedding p)‖ ≤ Eb*δ := by
      simpa only [norm_iteratedFDeriv_zero,Eb,mul_assoc] using (hjets _ hpc 0 (by omega)).1
    have hb1 : ‖iteratedFDeriv ℂ 1 b (originalNullRealEmbedding p)‖ ≤ Eb*δ := by
      simpa only [Eb,mul_assoc] using (hjets _ hpc 1 (by omega)).1
    have hd0 : ‖d (originalNullRealEmbedding p)‖ ≤ Ed*δ := by
      simpa only [norm_iteratedFDeriv_zero,Eb,Ed,mul_assoc] using (hjets _ hpc 0 (by omega)).2
    have hEd1 : Ed*δ ≤ 1 := by have h := mul_nonneg hEb.le hδ0; dsimp [E] at hSmallCorrection; nlinarith
    have hCorr := originalModelBox_correction_bound b d R (Eb*δ) (Ed*δ) p hrbox
      (by positivity) (by positivity) hEd1 hbR hb0 hb1 hd0
    have hCorr' : ‖originalModelBoxCorrection b d p‖ ≤ E*δ := by dsimp [E]; linarith only [hCorr]
    have hpcNorm : ‖p‖ ≤ 20*M := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp
    obtain ⟨hFrame,hInv⟩ := originalModelBox_frame_bounds r B γ H M hH hM.le hr hB hγ b d p hpcNorm
      (hCorr'.trans hSmallCorrection)
    let g := originalModelBoxActualFrame r B γ b d p
    have hBig : 1 ≤ originalModelBoxInverseBound H M :=
      (originalModelBoxFrameBound_one H M hH hM.le).trans (originalModelBoxFrameBound_le_inverse H M hH hM.le)
    have hPull (G : CoefficientSpace k) : coefficientEuclideanNorm (originalUpperCoefficientPullback G g) ≤
        originalModelBoxCoefficientFactor k Cp H M * coefficientEuclideanNorm G :=
      hpull _ (by linarith) G _ (hFrame.trans (originalModelBoxFrameBound_le_inverse H M hH hM.le))
    have hNear : coefficientEuclideanNorm (originalUpperCoefficientPullback F₀ (originalModelBoxCorrection b d p)-F₀) ≤
        Cc*(E*δ)*H := (hclose F₀ _ (hCorr'.trans hSmallCorrection)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hCorr' hCc0.le) hF₀norm (coefficientEuclideanNorm_nonneg _) (by positivity))
    have hDef : coefficientEuclideanNorm (originalUpperCoefficientPullback F g-F₀) ≤ τ := by
      have h := originalModelBox_coefficients_retained F F₀ (originalNullModelFlow r B γ p.1 p.2)
        (originalModelBoxCorrection b d p) (originalModelBoxCoefficientFactor k Cp H M) Cc (E*δ) H δ
        (by linarith) (originalNullModelFlow_coefficients F₀ f r B γ lam mu K hrγ hF₀ p.1 p.2) hdef hPull hNear
      dsimp [U] at hSmallWindow
      change coefficientEuclideanNorm (originalUpperCoefficientPullback F g-F₀) ≤ _ at h
      exact h.trans ((show originalModelBoxCoefficientFactor k Cp H M*δ+Cc*(E*δ)*H =
          (originalModelBoxCoefficientFactor k Cp H M+Cc*E*H)*δ by ring).trans_le hSmallWindow)
    refine ⟨hbReal p hrbox,hdReal,?_,?_,?_,?_,hDef,?_,?_⟩
    · have heq := (hroot _ hpe).1
      rw [originalNullNormalEquation_cartesian F n b r B γ p (hbReal p hrbox)] at heq
      have h := Complex.ofReal_eq_zero.mp heq
      simpa [originalNullCartesianGraph] using h
    · have hpiv := (hroot _ hpe).2.1
      rw [originalNullNormalEquation_cartesian F (n+1) b r B γ p (hbReal p hrbox),
        Complex.norm_real,Real.norm_eq_abs] at hpiv
      simpa [originalNullCartesianGraph] using hpiv
    · have heq := (hroot _ hpe).2.2.2.2.1
      rw [← hdReal, originalNullSlopeEquation_cartesian b r B γ R hrγ hbR hbReal p hrbox] at heq
      exact Complex.ofReal_eq_zero.mp heq
    · apply originalModelBox_coframe
      rw [show γ*p.2+originalNullRealRestriction d p-γ*p.2 = originalNullRealRestriction d p by ring]
      exact (Complex.abs_re_le_norm _).trans (hd0.trans hEd1)
    · exact (coefficientEuclideanNorm_sub_le _ _).trans (by linarith)
    · exact originalModelBox_outer_physical q Bphys e he he0 he1 F g H M Cp a hH hM.le hCp hpull hFrame hInv hstop

end PaperI
