import PaperILean.OriginalModelBoxRealNormalization

/-! I874–885 in the original coordinates, including the selected normalized
frame and all retained coefficient and physical bounds. -/

noncomputable section
namespace PaperI
open Matrix Set Metric Filter
open scoped Topology

theorem originalModelBox_selected_germs {k : ℕ} (F F₀ : CoefficientSpace k) (n N : ℕ)
    (r B γ H M δ Ca Cp τ : ℝ) (q : PhysicalSpace) (Bphys : PositiveFrame)
    (e : Fin 3 → ℝ) (a : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (h : OriginalModelBoxResult F F₀ n N r B γ H M δ Ca Cp τ q Bphys e a b d)
    (hrγ : r*γ=0) (hM : 0 < M)
    (c₀ d₀ : OriginalRealNullParameters → ℝ)
    (hc₀ : ContinuousAt c₀ 0) (hd₀ : ContinuousAt d₀ 0) (hc0 : c₀ 0 = 0) (hd0 : d₀ 0 = 0)
    (hNormal : ∀ᶠ p : OriginalRealNullParameters in 𝓝 0,
      originalNormalPhase F n ![c₀ p,p.1,p.2] = 0)
    (hNull : ∀ᶠ p : OriginalRealNullParameters in 𝓝 0,
      originalNullRealDt (originalNullRealDt c₀) p + 2*d₀ p*originalNullRealDt (originalNullRealDs c₀) p +
        (d₀ p)^2*originalNullRealDs (originalNullRealDs c₀) p = 0) :
    (c₀ =ᶠ[𝓝 (0 : OriginalRealNullParameters)] originalNullCartesianGraph r B γ b) ∧
    ((fun p => d₀ (originalNullModelParameters γ p)) =ᶠ[𝓝 (0 : OriginalRealNullParameters)]
      (fun p => γ*p.2+originalNullRealRestriction d p)) := by
  let R := originalModelBoxMiddleRadius M
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H M)
  let σ := originalModelBoxSlopeRadius H
  have hR : 0 < R := by dsimp [R,originalModelBoxMiddleRadius]; positivity
  have hR₀ : (0 : OriginalRealNullParameters) ∈ ball 0 R := mem_ball_self hR
  have hMaps (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
      originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball,dist_zero_right,originalNullRealEmbedding_norm] using hp
  have hR' : AnalyticOnNhd ℂ b (ball 0 R) := h.normal_analytic_middle
  have hNorm₀ := h.normal_slope_on_neighborhood (originalNullRealEmbedding 0) (hMaps _ hR₀)
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hNorm₀.2.2.1
  have hσ : 0 < σ := lt_of_le_of_lt (norm_nonneg _) hNorm₀.2.2.2.2.2.2.1
  have hcPar : ContinuousAt (originalNullModelParameters γ) (0 : OriginalRealNullParameters) :=
    (originalNullModelParameters_hasFDerivAt γ _).continuousAt
  have hPar0 : originalNullModelParameters γ (0 : OriginalRealNullParameters) = 0 := by
    simp [originalNullModelParameters]
  have hInv0 : originalNullCartesianParameters γ (0 : OriginalRealNullParameters) = 0 := by
    simp [originalNullCartesianParameters]
  have hPInv (p : OriginalRealNullParameters) :
      originalNullModelParameters γ (originalNullCartesianParameters γ p) = p := by
    rcases p with ⟨s,t⟩
    simp [originalNullCartesianParameters, originalNullModelParameters]
  let b₀ := fun p : OriginalRealNullParameters => c₀ (originalNullModelParameters γ p) -
    originalNullModelCenter r B γ p.1 p.2
  let d₀' := fun p : OriginalRealNullParameters => d₀ (originalNullModelParameters γ p)-γ*p.2
  have hbCont : ContinuousAt b₀ 0 := by
    exact (hc₀.comp_of_eq hcPar hPar0).sub (originalNullModelCenter_contDiff r B γ).continuous.continuousAt
  have hdCont : ContinuousAt d₀' 0 := by
    exact (hd₀.comp_of_eq hcPar hPar0).sub (continuousAt_const.mul continuous_snd.continuousAt)
  have hbSmall : ∀ᶠ p in 𝓝 0, ‖b₀ p‖ < ρ := by
    exact hbCont.norm.eventually_lt (show ContinuousAt (fun _ : OriginalRealNullParameters => ρ) 0 from continuousAt_const)
      (by simpa [b₀,hPar0,hc0,originalNullModelCenter] using hρ)
  have hdSmall : ∀ᶠ p in 𝓝 0, ‖d₀' p‖ < σ := by
    exact hdCont.norm.eventually_lt (show ContinuousAt (fun _ : OriginalRealNullParameters => σ) 0 from continuousAt_const)
      (by simpa [d₀',hPar0,hd0] using hσ)
  have hRealB (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
      (originalNullRealRestriction b p : ℂ) = b (originalNullRealEmbedding p) :=
    originalNullNormalRoot_real F n b r B γ R ρ
      (fun q hq => ⟨(h.normal_slope_on_neighborhood q hq).2.2.1,
        (h.normal_slope_on_neighborhood q hq).1,(h.normal_slope_on_neighborhood q hq).2.2.2.1⟩) p hp
  have hNormG := hcPar.eventually (show ∀ᶠ p : OriginalRealNullParameters in 𝓝 (originalNullModelParameters γ 0),
      originalNormalPhase F n ![c₀ p,p.1,p.2] = 0 by rwa [hPar0])
  have hbEq : ∀ᶠ p in 𝓝 (0 : OriginalRealNullParameters),
      c₀ (originalNullModelParameters γ p) = originalNullModelGraph r B γ b p := by
    filter_upwards [hbSmall,hNormG,isOpen_ball.mem_nhds hR₀] with p hp hs hR
    have hbRt := (h.normal_slope_on_neighborhood _ (hMaps _ hR)).2.2.2.1
    have heq : originalModelBoxNormalEquation F n r B γ (originalNullRealEmbedding p,(b₀ p : ℂ)) = 0 := by
      have hbFiber : originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) (originalNullRealEmbedding p)
          (b₀ p : ℂ) = fun i : Fin 3 =>
          ((![c₀ (originalNullModelParameters γ p),(originalNullModelParameters γ p).1,p.2] : PhysicalSpace) i : ℂ) := by
        funext i
        fin_cases i <;> simp [originalNullModelFiber,b₀,originalNullRealEmbedding,originalNullModelCenter,
          originalNullModelParameters]
      rw [originalModelBoxNormalEquation,hbFiber,originalComplexNormal_real]
      exact_mod_cast hs
    have hh := hbRt (b₀ p : ℂ) (by simpa using hp.le) heq
    rw [← hRealB p hR] at hh
    have hb₁ : b₀ p = originalNullRealRestriction b p := Complex.ofReal_injective hh
    unfold b₀ at hb₁
    unfold originalNullModelGraph
    linarith
  have hCart : c₀ =ᶠ[𝓝 (0 : OriginalRealNullParameters)] originalNullCartesianGraph r B γ b := by
    have hcont := (originalNullCartesian_hasFDerivAt γ (0 : OriginalRealNullParameters)).continuousAt
    have he := hcont.eventually (show ∀ᶠ p : OriginalRealNullParameters in 𝓝 (originalNullCartesianParameters γ 0),
      c₀ (originalNullModelParameters γ p) = originalNullModelGraph r B γ b p by rwa [hInv0])
    simpa only [hPInv,originalNullCartesianGraph] using he
  have hdd (Ds₀ Dt₀ : (OriginalRealNullParameters → ℝ) → OriginalRealNullParameters → ℝ)
      (hDs : ∀ f, Ds₀ f = fun p => fderiv ℝ f p ((1,0):OriginalRealNullParameters))
      (hDt : ∀ f, Dt₀ f = fun p => fderiv ℝ f p ((0,1):OriginalRealNullParameters)) :
      (Ds₀ c₀ =ᶠ[𝓝 (0 : OriginalRealNullParameters)] Ds₀ (originalNullCartesianGraph r B γ b)) ∧
      (Dt₀ c₀ =ᶠ[𝓝 (0 : OriginalRealNullParameters)] Dt₀ (originalNullCartesianGraph r B γ b)) := by
    constructor
    · rw [hDs,hDs]
      filter_upwards [hCart.eventuallyEq_nhds] with p hp
      exact congrArg (fun L : OriginalRealNullParameters →L[ℝ] ℝ => L (1,0)) hp.fderiv_eq
    · rw [hDt,hDt]
      filter_upwards [hCart.eventuallyEq_nhds] with p hp
      exact congrArg (fun L : OriginalRealNullParameters →L[ℝ] ℝ => L (0,1)) hp.fderiv_eq
  obtain ⟨hDy,hDz⟩ := hdd originalNullRealDs originalNullRealDt (fun _ => rfl) (fun _ => rfl)
  have hHess : ∀ᶠ q in 𝓝 (0 : OriginalRealNullParameters),
      originalNullRealDt (originalNullRealDt c₀) q = originalNullRealDt
        (originalNullRealDt (originalNullCartesianGraph r B γ b)) q ∧
      originalNullRealDt (originalNullRealDs c₀) q = originalNullRealDt
        (originalNullRealDs (originalNullCartesianGraph r B γ b)) q ∧
      originalNullRealDs (originalNullRealDs c₀) q = originalNullRealDs
        (originalNullRealDs (originalNullCartesianGraph r B γ b)) q := by
    filter_upwards [hDy.eventuallyEq_nhds,hDz.eventuallyEq_nhds] with q hy hz
    exact ⟨congrArg (fun L : OriginalRealNullParameters →L[ℝ] ℝ => L (0,1)) hz.fderiv_eq,
      congrArg (fun L : OriginalRealNullParameters →L[ℝ] ℝ => L (0,1)) hy.fderiv_eq,
      congrArg (fun L : OriginalRealNullParameters →L[ℝ] ℝ => L (1,0)) hy.fderiv_eq⟩
  have hNull' : ∀ᶠ p : OriginalRealNullParameters in 𝓝 (originalNullModelParameters γ 0),
      originalNullRealDt (originalNullRealDt c₀) p + 2*d₀ p*originalNullRealDt (originalNullRealDs c₀) p +
        (d₀ p)^2*originalNullRealDs (originalNullRealDs c₀) p = 0 := by rwa [hPar0]
  have hcT : Tendsto (originalNullModelParameters γ) (𝓝 (0 : OriginalRealNullParameters)) (𝓝 0) := by
    simpa only [hPar0] using hcPar.tendsto
  have hHess' := hcT.eventually hHess
  have hSlope := hcPar.eventually hNull'
  refine ⟨hCart,?_⟩
  filter_upwards [hdSmall,hSlope,hHess',isOpen_ball.mem_nhds hR₀] with p hs he hH hRp
  have hc := originalNullSlopeEquation_cartesian b r B γ R hrγ hR' hRealB p hRp (d₀' p)
  have hdRt := (h.normal_slope_on_neighborhood _ (hMaps _ hRp)).2.2.2.2.2.2.2
  have hzero : originalModelBoxSlopeEquation b r B γ (originalNullRealEmbedding p,(d₀' p : ℂ)) = 0 := by
    rw [hc]
    rw [← hH.1,← hH.2.1,← hH.2.2, show γ*p.2+d₀' p = d₀ (originalNullModelParameters γ p) by dsimp [d₀']; ring,
      he, Complex.ofReal_zero]
  have hdReal := originalNullSlopeRoot_real b d r B γ R σ hR' hRealB
    (fun q hq => ⟨(h.normal_slope_on_neighborhood q hq).2.2.2.2.2.2.1,
      (h.normal_slope_on_neighborhood q hq).2.2.2.2.1,(h.normal_slope_on_neighborhood q hq).2.2.2.2.2.2.2⟩)
    p hRp
  have hh := hdRt (d₀' p : ℂ) (by simpa using hs.le) hzero
  rw [← hdReal] at hh
  have hη : d₀' p = originalNullRealRestriction d p := Complex.ofReal_injective hh
  dsimp [d₀'] at hη
  linarith

def originalModelBoxOuterSlope (H M : ℝ) : ℝ := H*(20*M)+1

def originalModelBoxCompleteOuter {k : ℕ} (F F₀ : CoefficientSpace k) (n : ℕ)
    (r B γ H M Cp τ a : ℝ) (q : PhysicalSpace) (Bphys : PositiveFrame) (e : Fin 3 → ℝ)
    (b d : OriginalComplexNullParameters → ℂ) (p : OriginalRealNullParameters) : Prop :=
  let g := originalModelBoxActualFrame r B γ b d p
  let v := originalNullModelParameters γ p
  let c := originalNullCartesianGraph r B γ b
  let dF := γ*p.2+originalNullRealRestriction d p
  let D := originalModelBoxPhysicalFactor H M
  let L := originalModelBoxCoefficientFactor k Cp H M
  let Pouter := 1+H+τ+(1+2*D)*H+L*D/a
  originalUpperAffineEval g 0 = ![c v,v.1,v.2] ∧
  g 0 = originalNullRealDs c v ∧ g 1 = originalNullRealDt c v+dF*originalNullRealDs c v ∧ g 3 = dF ∧
  originalNormalPhase (originalUpperCoefficientPullback F g) n 0 = 0 ∧
  |dF| ≤ originalModelBoxOuterSlope H M ∧
  1/(2*H) ≤ |originalNullRealDt (originalNullRealDs c) v+dF*originalNullRealDs (originalNullRealDs c) v| ∧
  coefficientEuclideanNorm (originalUpperCoefficientPullback F g-F₀) ≤ τ/2 ∧
  originalModelBoxOuterPhysicalCondition q Bphys e F g H M Cp a ∧
  AugmentedTranslationStopped Pouter (originalUpperCoefficientPullback F g,
    originalModelBoxPhysicalCenter q Bphys g,(originalModelBoxPhysicalFrame Bphys g).val)

private theorem originalModelBox_augmented_state_norm {k : ℕ} (F : CoefficientSpace k)
    (p : PhysicalSpace) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    augmentedStateNorm (F,p,A) ≤ coefficientEuclideanNorm F+physicalEuclideanNorm p+matrixFullHSNorm A := by
  have hc : 0 ≤ coefficientEuclideanNorm F := coefficientEuclideanNorm_nonneg _
  have hp : 0 ≤ physicalEuclideanNorm p := physicalEuclideanNorm_nonneg _
  have hA : 0 ≤ matrixFullHSNorm A := matrixFullHSNorm_nonneg _
  apply (sq_le_sq₀ (augmentedStateNorm_nonneg _) (by linarith : 0 ≤ coefficientEuclideanNorm F+
    physicalEuclideanNorm p+matrixFullHSNorm A)).mp
  rw [augmentedStateNorm_sq]
  change coefficientEuclideanNorm F^2 + (∑ i, p i ^ 2) + ∑ i, ∑ j, A i j ^ 2 ≤ _
  rw [← matrixFullHSNorm_sq, ← coordinateL2Norm_sq]
  exact (by
    change coefficientEuclideanNorm F^2+physicalEuclideanNorm p^2+matrixFullHSNorm A^2 ≤ _
    nlinarith only [mul_nonneg hc hp,mul_nonneg hc hA,mul_nonneg hp hA])

private theorem originalModelBox_outer_stop {k : ℕ} (F : CoefficientSpace k) (p : PhysicalSpace)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (R s : ℝ) (hR : 0 < R) (hs : 0 ≤ s)
    (hN : coefficientEuclideanNorm F+physicalEuclideanNorm p+matrixFullHSNorm A ≤ R)
    (hS : R⁻¹ ≤ s) (hstop : ∀ u : PhysicalSpace, s^2 * physicalEuclideanNorm u^2 ≤
      coefficientEuclideanNorm (directionalCoefficientMap k u F)^2+physicalEuclideanNorm (A *ᵥ u)^2) :
    AugmentedTranslationStopped R (F,p,A) := by
  refine ⟨(originalModelBox_augmented_state_norm F p A).trans hN,?_⟩
  intro u
  have hsq := (sq_le_sq₀ (inv_nonneg.mpr hR.le) hs).mpr hS
  simpa [_root_.zpow_neg, inv_pow] using (mul_le_mul_of_nonneg_right hsq (sq_nonneg (physicalEuclideanNorm u))).trans
    (hstop u)

theorem originalModelBox_complete_outer {k : ℕ} (F F₀ : CoefficientSpace k) (n N : ℕ)
    (r B γ H M δ Ca Cp τ : ℝ) (q : PhysicalSpace) (Bphys : PositiveFrame)
    (e : Fin 3 → ℝ) (a : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (h : OriginalModelBoxResult F F₀ n N r B γ H M δ Ca Cp (τ/2) q Bphys e a b d)
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hM : 0 < M) (hτ : 0 < τ) (ha : 0 < a)
    (hγ : |γ| ≤ H) (hCp : 1 ≤ Cp) (hF₀ : coefficientEuclideanNorm F₀ ≤ H)
    (hq : physicalEuclideanNorm q ≤ H) (hBphys : matrixFullHSNorm Bphys.val ≤ H)
    (p : OriginalRealNullParameters) (hp : p ∈ closedBall 0 (20*M)) :
    originalModelBoxCompleteOuter F F₀ n r B γ H M Cp τ a q Bphys e b d p := by
  unfold originalModelBoxCompleteOuter
  dsimp only
  let R := originalModelBoxMiddleRadius M
  let g := originalModelBoxActualFrame r B γ b d p
  let v := originalNullModelParameters γ p
  let c := originalNullCartesianGraph r B γ b
  let dF := γ*p.2+originalNullRealRestriction d p
  let B' := originalModelBoxPhysicalFrame Bphys g
  let q' := originalModelBoxPhysicalCenter q Bphys g
  let D := originalModelBoxPhysicalFactor H M
  let L := originalModelBoxCoefficientFactor k Cp H M
  let Pouter := 1+H+τ+(1+2*D)*H+L*D/a
  have hpR : p ∈ ball (0 : OriginalRealNullParameters) R :=
    Metric.closedBall_subset_ball (by dsimp [R,originalModelBoxMiddleRadius]; linarith) hp
  have hmaps (z : OriginalRealNullParameters) (hz : z ∈ ball 0 R) :
      originalNullRealEmbedding z ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball,dist_zero_right,originalNullRealEmbedding_norm] using hz
  have hbReal : ∀ z ∈ ball (0 : OriginalRealNullParameters) R,
      (originalNullRealRestriction b z : ℂ) = b (originalNullRealEmbedding z) :=
    originalNullNormalRoot_real F n b r B γ R (originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H M))
      (fun z hz => ⟨(h.normal_slope_on_neighborhood z hz).2.2.1,
        (h.normal_slope_on_neighborhood z hz).1,(h.normal_slope_on_neighborhood z hz).2.2.2.1⟩)
  obtain ⟨_,hdReal,hNormal,_,_,_,hDef,hCoeff,hPhys⟩ := h.real_sheet_coframe_admissibility p hp
  have hCen : originalUpperAffineEval g 0 = ![c v,v.1,v.2] := by
    rw [OriginalHaarOrbitBody.evaluation_zero,originalModelBoxActualFrame_center]
    simp only [c,v,originalNullCartesianGraph,originalNullCartesianParameters_model]
    rfl
  have hNormG : originalNormalPhase (originalUpperCoefficientPullback F g) n 0 = 0 := by
    rw [originalUpperCoefficientPullback_normal _ _ _ hn, hCen]
    exact hNormal
  have hSlope : |dF| ≤ originalModelBoxOuterSlope H M := by
    have hpN : ‖p‖ ≤ 20*M := by simpa [Metric.mem_closedBall] using hp
    have hdt := (le_max_right ‖p.1‖ ‖p.2‖).trans hpN
    have hγt : |γ*p.2| ≤ H*(20*M) := by
      rw [abs_mul]
      exact mul_le_mul hγ hdt (abs_nonneg _) (by linarith)
    have hd := (h.normal_slope_on_neighborhood _ (hmaps p hpR)).2.2.2.2.2.2.1.le
    have hd' : |originalNullRealRestriction d p| ≤ 1 := by
      apply (Complex.abs_re_le_norm _).trans (hd.trans _)
      unfold originalModelBoxSlopeRadius
      apply (div_le_iff₀ (by positivity : 0 < 16*H^2)).mpr
      nlinarith
    exact (abs_add _ _).trans (add_le_add hγt hd')
  have hMixed : 1/(2*H) ≤ |originalNullRealDt (originalNullRealDs c) v+dF*originalNullRealDs (originalNullRealDs c) v| := by
    have hP := (h.normal_slope_on_neighborhood _ (hmaps p hpR)).2.2.2.2.2.1
    rw [← hdReal, originalModelBox_mixedCurvature_pivot r B γ R b h.normal_analytic_middle hbReal p hpR,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hP
    rw [show 1/(2*H) = (1/H)/2 by ring]
    linarith
  obtain ⟨hn₀,hn₁,hn₃⟩ := originalModelBoxActualFrame_normalizes r B γ R b d h.normal_analytic_middle p hpR
  refine ⟨hCen,hn₀,hn₁,hn₃,hNormG,hSlope,hMixed,hDef,hPhys,?_⟩
  have hL : 1 ≤ L := originalModelBoxCoefficientFactor_one k Cp H M hCp hH hM.le
  have hD : 1 ≤ D := originalModelBoxPhysicalFactor_one H M hH hM.le
  have hLD : 0 < L*D := by positivity
  have hOuter : 0 < Pouter := by dsimp [Pouter]; positivity
  have hStop : Pouter⁻¹ ≤ a/(L*D) := by
    have h : L*D/a ≤ Pouter := by
      have hHead : 0 ≤ (1+2*D)*H := by positivity
      dsimp [Pouter]
      linarith only [hHead,hH,hτ]
    have h' : Pouter⁻¹ ≤ (L*D/a)⁻¹ := (inv_le_inv₀ hOuter (by positivity : 0 < L*D/a)).mpr h
    simpa only [inv_div] using h'
  apply originalModelBox_outer_stop _ q' B'.val Pouter (a/(L*D)) hOuter (div_nonneg ha.le hLD.le) _ hStop hPhys.2.2.2.2
  have hcen := hPhys.1
  have hmat := hPhys.2.1
  have hcoeff' := hCoeff.trans (by linarith only [hF₀,hτ] : coefficientEuclideanNorm F₀+τ/2 ≤ H+τ)
  change physicalEuclideanNorm q' ≤ physicalEuclideanNorm q+D*matrixFullHSNorm Bphys.val at hcen
  change matrixFullHSNorm B'.val ≤ D*matrixFullHSNorm Bphys.val at hmat
  dsimp [Pouter]
  nlinarith only [hcoeff', hcen, hmat, hq,
    mul_le_mul_of_nonneg_left hBphys (show 0 ≤ D by linarith only [hD]), div_nonneg hLD.le ha.le]

/-- Paper I `geo:model-box`, I874–885. The normal and null functions are
the unique continuations of the given actual local sheet. The outer model
defect has unused margin `τ/2`. Physical outer windows use the fixed
polynomial enlargement chosen before the coefficient defect. -/
theorem original_null_model_box (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (k m N : ℕ) :
    ∃ Ca Cp Cc : ℝ, 1 ≤ Ca ∧ 1 ≤ Cp ∧ 1 ≤ Cc ∧
    ∀ (F F₀ : CoefficientSpace k) (f : ℝ → ℝ) (r B γ lam mu K H M δ τ a : ℝ)
      (q : PhysicalSpace) (Bphys : PositiveFrame) (e : Fin 3 → ℝ)
      (c₀ d₀ : OriginalRealNullParameters → ℝ),
    2 ≤ m → m ≤ k/2 → 1 ≤ H → 0 < M → 0 < τ → 0 < a →
    r*γ = 0 → |r| ≤ H → |B| ≤ H → |γ| ≤ H → 1/H ≤ |B| →
    (∀ x, phase F₀ x = f (originalNullModelInvariant r B γ x) +
      lam*originalNullModelTangential γ x + mu*x 2 + K) →
    coefficientEuclideanNorm F₀ ≤ H → originalNormalPhase F₀ (m-1) 0 = 0 →
    1/H ≤ |originalNormalPhase F₀ m 0| →
    physicalEuclideanNorm q ≤ H → matrixFullHSNorm Bphys.val ≤ H →
    HasFrameSingularValues Bphys e → e 0 ≤ e 1 → e 1 ≤ e 2 →
    (∀ u : PhysicalSpace, a^2*physicalEuclideanNorm u^2 ≤
      coefficientEuclideanNorm (directionalCoefficientMap k u F)^2 + physicalEuclideanNorm (Bphys.val *ᵥ u)^2) →
    ContinuousAt c₀ 0 → ContinuousAt d₀ 0 → c₀ 0 = 0 → d₀ 0 = 0 →
    (∀ᶠ p : OriginalRealNullParameters in 𝓝 0,
      originalNormalPhase F (m-1) ![c₀ p,p.1,p.2] = 0) →
    (∀ᶠ p : OriginalRealNullParameters in 𝓝 0,
      originalNullRealDt (originalNullRealDt c₀) p + 2*d₀ p*originalNullRealDt (originalNullRealDs c₀) p +
        (d₀ p)^2*originalNullRealDs (originalNullRealDs c₀) p = 0) →
    let T := originalModelBoxThreshold k (m-1) Ca Cp Cc H M (τ/2)
    0 < T ∧ (coefficientEuclideanNorm (F-F₀) ≤ δ → δ ≤ T →
    ∃ b d : OriginalComplexNullParameters → ℂ,
      OriginalModelBoxResult F F₀ (m-1) N r B γ H M δ Ca Cp (τ/2) q Bphys e a b d ∧
      (c₀ =ᶠ[𝓝 (0 : OriginalRealNullParameters)] originalNullCartesianGraph r B γ b) ∧
      ((fun p => d₀ (originalNullModelParameters γ p)) =ᶠ[𝓝 (0 : OriginalRealNullParameters)]
        (fun p => γ*p.2+originalNullRealRestriction d p)) ∧
      ∀ p ∈ closedBall (0 : OriginalRealNullParameters) (20*M),
        originalModelBoxCompleteOuter F F₀ (m-1) r B γ H M Cp τ a q Bphys e b d p ∧
        ∀ v : OriginalRealNullParameters,
          let h := fderiv ℝ (originalNullModelParameters γ) p v
          let dF := γ*p.2+originalNullRealRestriction d p
          (![h.1-dF*h.2,h.2] : Fin 2 → ℝ) = originalNullCoframe γ p.2 dF *ᵥ ![v.1,v.2]) := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hmain⟩ := originalModelBoxTheorem hIFT hCauchy k m N
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro F F₀ f r B γ lam mu K H M δ τ a q Bphys e c₀ d₀ hm _hdegree hH hM hτ ha hrγ hr hB hγ hB'
    hF₀ hF₀Norm hzero hpiv hq hMphys he he0 he1 hstop hcCont hdCont hc₀ hd₀ hNormal hSlope
  obtain ⟨hT,h⟩ := hmain F F₀ f r B γ lam mu K H M δ (τ/2) a q Bphys e hm hH hM (by linarith) ha
    hrγ hr hB hγ hB' hF₀ hF₀Norm hzero hpiv he he0 he1 hstop
  refine ⟨hT,?_⟩
  intro hDef hδ
  obtain ⟨b,d,hrts⟩ := h hDef hδ
  obtain ⟨hc,hd⟩ := originalModelBox_selected_germs F F₀ (m-1) N r B γ H M δ Ca Cp (τ/2) q Bphys e a b d
    hrts hrγ hM c₀ d₀ hcCont hdCont hc₀ hd₀ hNormal hSlope
  refine ⟨b,d,hrts,hc,hd,?_⟩
  intro p hp
  exact ⟨originalModelBox_complete_outer F F₀ (m-1) N r B γ H M δ Ca Cp τ q Bphys e a b d hrts
    (by omega) hH hM hτ ha hγ hCp hF₀Norm hq hMphys p hp,
    fun v => originalNullModelCoframe_differential γ (γ*p.2+originalNullRealRestriction d p) p v⟩

end PaperI
