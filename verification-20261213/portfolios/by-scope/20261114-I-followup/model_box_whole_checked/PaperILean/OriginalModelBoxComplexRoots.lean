import PaperILean.OriginalModelBoxSlope

/-! The analytic part of I874, with fixed nested radii measured in the
model's two tangential parameters. -/

noncomputable section
namespace PaperI
open Set Metric

def originalModelBoxOuterRadius (M : ℝ) : ℝ := 20*M+3

def originalModelBoxMiddleRadius (M : ℝ) : ℝ := 20*M+2

def originalModelBoxNormalBound (k n : ℕ) (H M : ℝ) : ℝ :=
  originalModelBoxPolynomialBound k (n+2) H (originalModelBoxOuterRadius M)

theorem originalModelBoxPolynomialBound_order (k a b : ℕ) (H R : ℝ)
    (hH : 1 ≤ H) (hR : 0 ≤ R) (hab : a ≤ b) :
    originalModelBoxPolynomialBound k a H R ≤ originalModelBoxPolynomialBound k b H R := by
  unfold originalModelBoxPolynomialBound originalModelBoxSize
  have h : ((k : ℝ)+1)^a ≤ ((k : ℝ)+1)^b :=
    pow_le_pow_right₀ (by have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _; linarith) hab
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

theorem originalModelBox_complex_roots (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (k n N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (F F₀ : CoefficientSpace k) (f : ℝ → ℝ) (r B γ lam mu K H M δ : ℝ),
      1 ≤ n → 1 ≤ H → 0 < M → r*γ = 0 → |r| ≤ H → |B| ≤ H → |γ| ≤ H → 1/H ≤ |B| →
      (∀ x, phase F₀ x = f (originalNullModelInvariant r B γ x) +
        lam*originalNullModelTangential γ x + mu*x 2 + K) →
      coefficientEuclideanNorm F₀ ≤ H → originalNormalPhase F₀ n 0 = 0 →
      1/H ≤ |originalNormalPhase F₀ (n+1) 0| → coefficientEuclideanNorm (F-F₀) ≤ δ →
      let L := originalModelBoxNormalBound k n H M
      (L*δ ≤ originalModelBoxNormalRadius H L / (4*H)) →
      ((1+H)*(C*(2*H*L*δ)) ≤ originalModelBoxSlopeRadius H / (4*H)) →
      ∃ b d : OriginalComplexNullParameters → ℂ,
        AnalyticOnNhd ℂ b (ball 0 (originalModelBoxOuterRadius M)) ∧
        AnalyticOnNhd ℂ d (ball 0 (originalModelBoxMiddleRadius M)) ∧
        (∀ p ∈ ball 0 (originalModelBoxMiddleRadius M),
          originalModelBoxNormalEquation F n r B γ (p,b p) = 0 ∧
          1/(2*H) ≤ ‖originalModelBoxNormalEquation F (n+1) r B γ (p,b p)‖ ∧
          ‖b p‖ < originalModelBoxNormalRadius H L ∧
          (∀ w : ℂ, ‖w‖ ≤ originalModelBoxNormalRadius H L →
            originalModelBoxNormalEquation F n r B γ (p,w) = 0 → w = b p) ∧
          originalModelBoxSlopeEquation b r B γ (p,d p) = 0 ∧
          1/H ≤ ‖deriv (fun w => originalModelBoxSlopeEquation b r B γ (p,w)) (d p)‖ ∧
          ‖d p‖ < originalModelBoxSlopeRadius H ∧
          (∀ w : ℂ, ‖w‖ ≤ originalModelBoxSlopeRadius H →
            originalModelBoxSlopeEquation b r B γ (p,w) = 0 → w = d p)) ∧
        (∀ p ∈ closedBall 0 (20*M), ∀ j ≤ max N 2,
          ‖iteratedFDeriv ℂ j b p‖ ≤ C*(2*H*L*δ) ∧
          ‖iteratedFDeriv ℂ j d p‖ ≤ C*(H*(1+H)*(C*(2*H*L*δ)))) := by
  obtain ⟨C,hC,hEstimate⟩ := hCauchy (max N 2)
  refine ⟨C,hC,?_⟩
  intro F F₀ f r B γ lam mu K H M δ hn hH hM hrγ hr hB hγ hB' hF₀ hF₀norm hPiv0 hPiv hDefect
  dsimp only
  intro hNormalSmall hSlopeSmall
  let R := originalModelBoxOuterRadius M
  let S := originalModelBoxMiddleRadius M
  let L := originalModelBoxNormalBound k n H M
  let ε := C*(2*H*L*δ)
  have hR : 0 < R := by dsimp [R, originalModelBoxOuterRadius]; positivity
  have hS : 0 < S := by dsimp [S, originalModelBoxMiddleRadius]; positivity
  have hSR : S+1 ≤ R := by dsimp [S,R,originalModelBoxMiddleRadius,originalModelBoxOuterRadius]; linarith
  have hL : 1 ≤ L := originalModelBoxPolynomialBound_one_le _ _ _ _ hH hR.le
  have hδ : 0 ≤ δ := (coefficientEuclideanNorm_nonneg _).trans hDefect
  have hb0 : 0 ≤ 2*H*L*δ := by positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hL₀ : originalModelBoxPolynomialBound k n H R ≤ L :=
    originalModelBoxPolynomialBound_order k n (n+2) H R hH hR.le (by omega)
  have hL₁ : originalModelBoxPolynomialBound k (n+1) H R ≤ L :=
    originalModelBoxPolynomialBound_order k (n+1) (n+2) H R hH hR.le (by omega)
  obtain ⟨b,hb,hNormal⟩ := originalModelBox_normal_root hIFT F F₀ f n hn r B γ lam mu K H R L δ
    hH hR hL hrγ hr hB hγ hF₀ hF₀norm hPiv0 hPiv hL₀ hL₁ le_rfl hDefect hNormalSmall
  have hJets := hEstimate b R S (2*H*L*δ) hS hSR hb0 hb (fun p hp => (hNormal p hp).1)
  have hsub : ball (0 : OriginalComplexNullParameters) S ⊆ ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨d,hd,hSlope⟩ := originalModelBox_slope_root hIFT b r B γ H S ε hH hS hε hr hγ hB'
    (fun p hp => hb p (hsub hp))
    (by
      intro p hp j hj
      have hj' : j ≤ 2 := by simp at hj; rcases hj with rfl | rfl <;> norm_num
      exact hJets j (hj'.trans (le_max_right _ _)) p hp) hSlopeSmall
  have hfinal : closedBall (0 : OriginalComplexNullParameters) (20*M) ⊆ ball 0 S :=
    Metric.closedBall_subset_ball (by dsimp [S,originalModelBoxMiddleRadius]; linarith)
  have hderiv : ∀ p ∈ closedBall (0 : OriginalComplexNullParameters) (20*M),
      ∀ j ≤ max N 2, ‖iteratedFDeriv ℂ j d p‖ ≤ C*(H*(1+H)*ε) := by
    have hrad : 0 < 20*M+1 := by positivity
    have hshrink : 20*M+1+1 ≤ S := by dsimp [S,originalModelBoxMiddleRadius]; linarith
    have hOnOpen := hEstimate d S (20*M+1) (H*(1+H)*ε) hrad hshrink (by positivity) hd
      (fun p hp => (hSlope p hp).1)
    intro p hp j hj
    exact hOnOpen j hj p (Metric.closedBall_subset_ball (by linarith : 20*M < 20*M+1) hp)
  refine ⟨b,d,hb,hd,?_,?_⟩
  · intro p hp
    obtain ⟨_,hbDisc,hbEq,hbPiv,hbU⟩ := hNormal p (hsub hp)
    obtain ⟨_,hdDisc,hdEq,hdPiv,hdU⟩ := hSlope p hp
    rw [(originalModelBoxSlopeEquation_deriv b r B γ p (d p)).deriv]
    exact ⟨hbEq,hbPiv,hbDisc,hbU,hdEq,hdPiv,hdDisc,hdU⟩
  · exact fun p hp j hj => ⟨hJets j hj p (hfinal hp), hderiv p hp j hj⟩

end PaperI
