import PaperILean.OriginalModelBoxTheorem

/-! The actual original normal and null tangent normalization, including
the coordinate comparison and the selected mixed-curvature pivot. -/

noncomputable section
namespace PaperI
open Matrix Set Metric Filter
open scoped Topology

def originalNullModelParameterDerivative (γ : ℝ) (p : OriginalRealNullParameters) :
    OriginalRealNullParameters →L[ℝ] OriginalRealNullParameters :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + (γ*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem originalNullModelParameters_hasFDerivAt (γ : ℝ) (p : OriginalRealNullParameters) :
    HasFDerivAt (originalNullModelParameters γ) (originalNullModelParameterDerivative γ p) p := by
  have h := originalNullCartesian_hasFDerivAt (-γ) p
  convert h using 1
  · funext q
    change (q.1+γ*q.2^2/2,q.2) = (q.1-(-γ)*q.2^2/2,q.2)
    congr 1
    ring
  · apply ContinuousLinearMap.ext
    intro z
    simp [originalNullModelParameterDerivative, originalNullCartesianDerivative]

theorem originalNullModelCoframe_differential (γ d : ℝ) (p v : OriginalRealNullParameters) :
    let h := fderiv ℝ (originalNullModelParameters γ) p v
    (![h.1-d*h.2,h.2] : Fin 2 → ℝ) = originalNullCoframe γ p.2 d *ᵥ ![v.1,v.2] := by
  dsimp only
  rw [(originalNullModelParameters_hasFDerivAt γ p).fderiv, originalNullCoframe_apply]
  simp [originalNullModelParameterDerivative, mul_assoc]

theorem originalNullCartesian_partials (γ : ℝ) (g : OriginalRealNullParameters → ℝ)
    (p : OriginalRealNullParameters) (h : ContDiffAt ℝ 2 g (originalNullCartesianParameters γ p)) :
    let c := fun q => g (originalNullCartesianParameters γ q)
    let q := originalNullCartesianParameters γ p
    originalNullRealDs c p = originalNullRealDs g q ∧
    originalNullRealDt c p = originalNullRealDt g q - γ*p.2*originalNullRealDs g q ∧
    originalNullRealDs (originalNullRealDs c) p = originalNullRealDs (originalNullRealDs g) q ∧
    originalNullRealDt (originalNullRealDs c) p = originalNullRealDt (originalNullRealDs g) q -
      γ*p.2*originalNullRealDs (originalNullRealDs g) q := by
  dsimp only
  let q := originalNullCartesianParameters γ p
  have hsv (w : OriginalRealNullParameters) (hw : DifferentiableAt ℝ g (originalNullCartesianParameters γ w)) :
      originalNullRealDs (fun v => g (originalNullCartesianParameters γ v)) w =
        originalNullRealDs g (originalNullCartesianParameters γ w) := by
    rw [originalNullRealDs, originalNullCartesian_realDerivative γ g w hw]
    simp [originalNullRealDs]
  have htv (G : OriginalRealNullParameters → ℝ) (w : OriginalRealNullParameters)
      (hw : DifferentiableAt ℝ G (originalNullCartesianParameters γ w)) :
      originalNullRealDt (fun v => G (originalNullCartesianParameters γ v)) w =
        originalNullRealDt G (originalNullCartesianParameters γ w) -
          γ*w.2*originalNullRealDs G (originalNullCartesianParameters γ w) := by
    rw [originalNullRealDt, originalNullCartesian_realDerivative γ G w hw]
    have hv : ((0 : ℝ)-γ*w.2*1,(1 : ℝ)) = (0,1)-(γ*w.2) • (1,0) := by ext <;> simp
    rw [hv,map_sub,ContinuousLinearMap.map_smul]
    rfl
  have hsD : DifferentiableAt ℝ (originalNullRealDs g) q := by
    exact ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hnear := (originalNullCartesian_hasFDerivAt γ p).continuousAt.eventually
    (h.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))
  have he : originalNullRealDs (fun v => g (originalNullCartesianParameters γ v)) =ᶠ[𝓝 p]
      (fun v => originalNullRealDs g (originalNullCartesianParameters γ v)) := by
    filter_upwards [hnear] with v hv
    exact hsv v (hv.differentiableAt (by norm_num))
  have hg := h.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  refine ⟨hsv p hg, htv g p hg,?_,?_⟩
  · rw [originalNullRealDs, he.fderiv_eq, originalNullCartesian_realDerivative γ _ p hsD]
    simp [q,originalNullRealDs]
  · rw [originalNullRealDt, he.fderiv_eq]
    exact htv (originalNullRealDs g) p hsD

theorem originalModelBoxActualFrame_normalizes (r B γ R : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (hb : AnalyticOnNhd ℂ b (ball 0 R)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
    let g := originalModelBoxActualFrame r B γ b d p
    let c := originalNullCartesianGraph r B γ b
    let v := originalNullModelParameters γ p
    let dF := γ*p.2+originalNullRealRestriction d p
    g 0 = originalNullRealDs c v ∧
    g 1 = originalNullRealDt c v+dF*originalNullRealDs c v ∧ g 3 = dF := by
  dsimp only
  let X := originalNullModelGraph r B γ b
  let v := originalNullModelParameters γ p
  have hX : ContDiffAt ℝ 2 X p := (originalNullModelCenter_contDiff r B γ).contDiffAt.add
    (originalNullRestriction_analytic_contDiffAt b R hb hp)
  have h := originalNullCartesian_partials γ X v (by simpa [v] using hX)
  dsimp only at h
  rw [originalNullCartesianParameters_model] at h
  obtain ⟨hcs,hct,_,_⟩ := h
  have hv : v.2 = p.2 := rfl
  rw [hv] at hct
  obtain ⟨hs,ht,_,_,_⟩ := originalNullModelGraph_partials r B γ R b hb p hp
  change originalNullRealDs X p = _ at hs
  change originalNullRealDt X p = _ at ht
  change _ = originalNullRealDs (fun w => X (originalNullCartesianParameters γ w)) v ∧
    _ = originalNullRealDt (fun w => X (originalNullCartesianParameters γ w)) v +
      (γ*p.2+originalNullRealRestriction d p)*originalNullRealDs (fun w => X (originalNullCartesianParameters γ w)) v ∧ _
  rw [hcs,hct,hs,ht]
  simp [originalModelBoxActualFrame, originalModelBoxCorrection, originalUpperAffineComp, originalNullModelFlow]
  ring

theorem originalModelBox_mixedCurvature_pivot (r B γ R : ℝ) (b : OriginalComplexNullParameters → ℂ)
    (hb : AnalyticOnNhd ℂ b (ball 0 R))
    (hr : ∀ p ∈ ball (0 : OriginalRealNullParameters) R, (originalNullRealRestriction b p : ℂ) =
      b (originalNullRealEmbedding p)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) (η : ℝ) :
    let c := originalNullCartesianGraph r B γ b
    let v := originalNullModelParameters γ p
    let dF := γ*p.2+η
    deriv (fun w => originalModelBoxSlopeEquation b r B γ (originalNullRealEmbedding p,w)) (η : ℂ) =
      ((2*(originalNullRealDt (originalNullRealDs c) v+dF*originalNullRealDs (originalNullRealDs c) v) : ℝ) : ℂ) := by
  dsimp only
  let X := originalNullModelGraph r B γ b
  let v := originalNullModelParameters γ p
  have hX : ContDiffAt ℝ 2 X p := (originalNullModelCenter_contDiff r B γ).contDiffAt.add
    (originalNullRestriction_analytic_contDiffAt b R hb hp)
  have h := originalNullCartesian_partials γ X v (by simpa [v] using hX)
  dsimp only at h
  rw [originalNullCartesianParameters_model] at h
  obtain ⟨_,_,hss,hst⟩ := h
  have hv : v.2 = p.2 := rfl
  rw [hv] at hst
  obtain ⟨_,_,hXss,hXst,_⟩ := originalNullModelGraph_partials r B γ R b hb p hp
  change originalNullRealDs (originalNullRealDs X) p = _ at hXss
  change originalNullRealDt (originalNullRealDs X) p = _ at hXst
  obtain ⟨hs,_⟩ := originalNullPartial_roots_real b R hb hr
  obtain ⟨hsReal,htReal⟩ := originalNullPartial_roots_real (originalModelBoxDs b) R
    (originalModelBoxDs_analytic hb) hs
  obtain ⟨hcs,hct,_⟩ := originalNullRealDD_restrict b R hb p hp
  rw [(originalModelBoxSlopeEquation_deriv b r B γ _ _).deriv]
  change _ = ((2*(originalNullRealDt (originalNullRealDs (fun w => X (originalNullCartesianParameters γ w))) v +
    (γ*p.2+η)*originalNullRealDs (originalNullRealDs (fun w => X (originalNullCartesianParameters γ w))) v) : ℝ) : ℂ)
  rw [hss,hst,hXss,hXst,hcs,hct]
  push_cast
  rw [hsReal p hp,htReal p hp]
  ring

end PaperI
