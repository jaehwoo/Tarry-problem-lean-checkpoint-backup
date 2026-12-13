import PaperILean.OriginalFullParentCoreRootJets
import PaperILean.OriginalFullParentCoreRates

/-! Identification of the actual pullback frame in the two quantitative
real root discs of the same original model box. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Filter Metric
open scoped Topology

abbrev coordinatePair : (Fin 2 → ℝ) ≃L[ℝ] OriginalRealNullParameters :=
  ContinuousLinearEquiv.finTwoArrow ℝ ℝ

theorem coordinatePair_eq (v : Fin 2 → ℝ) : coordinatePair v = (v 0,v 1) := by rfl

theorem coordinatePair_symm_eq (q : OriginalRealNullParameters) : coordinatePair.symm q = ![q.1,q.2] := by
  ext i; fin_cases i <;> rfl

theorem real_hessian_direction (c : OriginalRealNullParameters → ℝ) (q : OriginalRealNullParameters)
    (hc : ContDiffAt ℝ 2 c q) (d : ℝ) :
    fderiv ℝ (fderiv ℝ c) q (d,1) (d,1) = originalNullRealDt (originalNullRealDt c) q +
      2*d*originalNullRealDt (originalNullRealDs c) q + d^2*originalNullRealDs (originalNullRealDs c) q := by
  let H := fderiv ℝ (fderiv ℝ c) q
  let Y := ((1,0) : OriginalRealNullParameters)
  let Z := ((0,1) : OriginalRealNullParameters)
  have hD : DifferentiableAt ℝ (fderiv ℝ c) q := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hproj (u v : OriginalRealNullParameters) : fderiv ℝ (fun w => fderiv ℝ c w v) q u = H u v := by
    have h := originalNormal_clm_apply_fderiv (fderiv ℝ c) (fun _ => v) q u hD (differentiableAt_const _)
    simpa [H] using h
  have hs : H Y Z = H Z Y := (hc.isSymmSndFDerivAt (by norm_num)).eq _ _
  have he : ((d,1) : OriginalRealNullParameters) = d • Y+Z := by ext <;> simp [Y,Z]
  change H (d,1) (d,1) = fderiv ℝ (fun w => fderiv ℝ c w Z) q Z +
    2*d*fderiv ℝ (fun w => fderiv ℝ c w Y) q Z + d^2*fderiv ℝ (fun w => fderiv ℝ c w Y) q Y
  rw [hproj,hproj,hproj,he]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hs]
  ring

theorem coordinatePair_graph_first (c : OriginalRealNullParameters → ℝ) (q w : OriginalRealNullParameters)
    (hc : DifferentiableAt ℝ c q) :
    fderiv ℝ (c ∘ coordinatePair) (coordinatePair.symm q) (coordinatePair.symm w) = fderiv ℝ c q w := by
  have hf : HasFDerivAt (c ∘ coordinatePair) ((fderiv ℝ c q).comp coordinatePair.toContinuousLinearMap)
      (coordinatePair.symm q) := by
    apply HasFDerivAt.comp
    · simpa only [ContinuousLinearEquiv.apply_symm_apply] using hc.hasFDerivAt
    · exact coordinatePair.toContinuousLinearMap.hasFDerivAt
  rw [hf.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]

theorem coordinatePair_graph_second (c : OriginalRealNullParameters → ℝ) (q u w : OriginalRealNullParameters)
    (hc : ContDiffAt ℝ 2 c q) :
    fderiv ℝ (fderiv ℝ (c ∘ coordinatePair)) (coordinatePair.symm q) (coordinatePair.symm u) (coordinatePair.symm w) =
      fderiv ℝ (fderiv ℝ c) q u w := by
  let v := coordinatePair.symm q
  let c' : (Fin 2 → ℝ) → ℝ := c ∘ coordinatePair
  have hv : coordinatePair v = q := coordinatePair.apply_symm_apply q
  have hCD : ContDiffAt ℝ 2 c' v := by
    have h' : ContDiffAt ℝ 2 c (coordinatePair v) := hv.symm ▸ hc
    exact h'.comp v coordinatePair.toContinuousLinearMap.contDiff.contDiffAt
  have hnear : ∀ᶠ p in 𝓝 v, ContDiffAt ℝ 2 c (coordinatePair p) := by
    apply coordinatePair.continuous.continuousAt.eventually
    rw [hv]
    exact hc.eventually (by norm_num)
  have he : (fun p => fderiv ℝ c' p (coordinatePair.symm w)) =ᶠ[𝓝 v]
      ((fun r => fderiv ℝ c r w) ∘ coordinatePair) := by
    filter_upwards [hnear] with p hp
    have h := coordinatePair_graph_first c (coordinatePair p) w (hp.differentiableAt (by norm_num))
    simpa only [c',Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using h
  have hcD := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcD' := (hCD.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ := originalNormal_clm_apply_fderiv (fderiv ℝ c') (fun _ => coordinatePair.symm w) v
    (coordinatePair.symm u) hcD' (differentiableAt_const _)
  have h₂ := originalNormal_clm_apply_fderiv (fderiv ℝ c) (fun _ => w) q u hcD (differentiableAt_const _)
  have h₁' : fderiv ℝ (fun p => fderiv ℝ c' p (coordinatePair.symm w)) v (coordinatePair.symm u) =
      fderiv ℝ (fderiv ℝ c') v (coordinatePair.symm u) (coordinatePair.symm w) := by simpa using h₁
  have h₂' : fderiv ℝ (fun p => fderiv ℝ c p w) q u = fderiv ℝ (fderiv ℝ c) q u w := by simpa using h₂
  rw [← h₁',← h₂',he.fderiv_eq]
  apply coordinatePair_graph_first
  exact ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)

theorem modelBox_realNormal_chart {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (r B γ : ℝ) (p : OriginalRealNullParameters) (x : ℝ) :
    originalModelBoxNormalEquation F n r B γ (originalNullRealEmbedding p,
      ((x-originalNullModelCenter r B γ p.1 p.2 : ℝ) : ℂ)) =
      (originalNormalPhase F n ![x,(originalNullModelParameters γ p).1,p.2] : ℂ) := by
  unfold originalModelBoxNormalEquation
  have hx : originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) (originalNullRealEmbedding p)
      ((x-originalNullModelCenter r B γ p.1 p.2 : ℝ) : ℂ) =
      fun i : Fin 3 => ((![x,(originalNullModelParameters γ p).1,p.2] : PhysicalSpace) i : ℂ) := by
    ext i
    fin_cases i
    · simp [originalNullModelFiber,originalNullModelCenter,originalNullRealEmbedding]
    · simp [originalNullModelFiber,originalNullRealEmbedding,originalNullModelParameters]
    · simp [originalNullModelFiber,originalNullRealEmbedding]
  rw [hx,originalComplexNormal_real]

theorem cartesian_modelParameters_inverse (γ : ℝ) (q : OriginalRealNullParameters) :
    originalNullModelParameters γ (originalNullCartesianParameters γ q) = q := by
  rcases q with ⟨s,t⟩
  simp [originalNullModelParameters,originalNullCartesianParameters]

theorem modelBox_graph_contDiffAt (r B γ R : ℝ) (b : OriginalComplexNullParameters → ℂ)
    (hb : AnalyticOnNhd ℂ b (ball 0 R)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
    ContDiffAt ℝ 2 (originalNullCartesianGraph r B γ b) (originalNullModelParameters γ p) := by
  have hG : ContDiffAt ℝ 2 (originalNullModelGraph r B γ b) p :=
    (originalNullModelCenter_contDiff r B γ).contDiffAt.add (originalNullRestriction_analytic_contDiffAt b R hb hp)
  have hC : ContDiff ℝ 2 (originalNullCartesianParameters γ) := by
    show ContDiff ℝ 2 (fun q : OriginalRealNullParameters => (q.1-γ*q.2^2/2,q.2))
    simp only [div_eq_mul_inv]
    fun_prop
  change ContDiffAt ℝ 2 (originalNullModelGraph r B γ b ∘ originalNullCartesianParameters γ)
    (originalNullModelParameters γ p)
  exact (by rwa [originalNullCartesianParameters_model] : ContDiffAt ℝ 2 (originalNullModelGraph r B γ b)
    (originalNullCartesianParameters γ (originalNullModelParameters γ p))).comp
      (originalNullModelParameters γ p) hC.contDiffAt

theorem originalNullFrameRows_cartesian_graph_iff {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (c : OriginalRealNullParameters → ℝ) (v : OriginalRealNullParameters) (g : Fin 6 → ℝ)
    (hc : ContDiffAt ℝ 2 c v)
    (hroot : ∀ᶠ u in 𝓝 v, originalNormalPhase F n ![c u,u.1,u.2] = 0)
    (hκ : originalNormalPhase F (n+1) ![c v,v.1,v.2] ≠ 0)
    (hx : g 2 = c v) (hy : g 4 = v.1) (hz : g 5 = v.2) :
    originalNullFrameRows F n g ↔ g 0 = originalNullRealDs c v ∧
      g 1 = originalNullRealDt c v+g 3*originalNullRealDs c v ∧
      originalNullRealDt (originalNullRealDt c) v +2*(g 3)*originalNullRealDt (originalNullRealDs c) v +
        (g 3)^2*originalNullRealDs (originalNullRealDs c) v = 0 := by
  let c' := c ∘ coordinatePair
  let w := coordinatePair.symm v
  have hv : coordinatePair w = v := coordinatePair.apply_symm_apply _
  have hw : w = ![v.1,v.2] := coordinatePair_symm_eq _
  have hcw : ContDiffAt ℝ 2 c' w :=
    (hv.symm ▸ hc : ContDiffAt ℝ 2 c (coordinatePair w)).comp w coordinatePair.toContinuousLinearMap.contDiff.contDiffAt
  have hroot' : ∀ᶠ t in 𝓝 w, originalNormalPhase F n (originalNormalLift c' t) = 0 := by
    have hcont : Tendsto (fun t => coordinatePair t) (𝓝 w) (𝓝 v) := by
      rw [← hv]
      exact coordinatePair.continuous.continuousAt
    filter_upwards [hcont.eventually hroot] with t ht
    exact ht
  have hκ' : originalNormalPhase F (n+1) (originalNormalLift c' w) ≠ 0 := by
    simpa [originalNormalLift,c',Function.comp_apply,hv,hw] using hκ
  have he : (![g 0,g 1,c' w,g 3,w 0,w 1] : Fin 6 → ℝ) = g := by
    ext i
    fin_cases i <;> simp [c',hv,hw,hx,hy,hz]
  have hY := coordinatePair_graph_first c v (1,0) (hc.differentiableAt (by norm_num))
  have hZ := coordinatePair_graph_first c v (g 3,1) (hc.differentiableAt (by norm_num))
  have hS := coordinatePair_graph_second c v (g 3,1) (g 3,1) hc
  rw [coordinatePair_symm_eq (1,0)] at hY
  rw [coordinatePair_symm_eq (g 3,1)] at hZ hS
  have hZ' : fderiv ℝ c v (g 3,1) = originalNullRealDt c v+g 3*originalNullRealDs c v := by
    have hu : ((g 3,1) : OriginalRealNullParameters) = (0,1)+(g 3) • (1,0) := by ext <;> simp
    rw [hu,map_add,map_smul]
    rfl
  have h := originalNullFrameRows_graph_iff F n c' w (g 1) (g 0) (g 3) hcw hroot' hκ'
  rw [he,hY,hZ,hZ',hS,real_hessian_direction c v hc] at h
  exact h

theorem originalNullFrame_mixed_graph {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (c : OriginalRealNullParameters → ℝ) (q : OriginalRealNullParameters) (g : Fin 6 → ℝ)
    (hc : ContDiffAt ℝ 2 c q)
    (hroot : ∀ᶠ v in 𝓝 q, originalNormalPhase F n ![c v,v.1,v.2] = 0)
    (hC : frameCenter g = ![c q,q.1,q.2])
    (hY : g 0 = originalNullRealDs c q)
    (hZ : g 1 = originalNullRealDt c q+g 3*originalNullRealDs c q) :
    normalSecondForm F n (frameCenter g) (frameZ g) (frameY g) =
      -(originalNullRealDt (originalNullRealDs c) q+g 3*originalNullRealDs (originalNullRealDs c) q)*
        originalNormalPhase F (n+1) (frameCenter g) := by
  let v := coordinatePair.symm q
  let c' := c ∘ coordinatePair
  have hv : coordinatePair v = q := coordinatePair.apply_symm_apply _
  let y := ((1,0) : OriginalRealNullParameters)
  let z := ((g 3,1) : OriginalRealNullParameters)
  have hc' : ContDiffAt ℝ 2 c' v := (hv.symm ▸ hc : ContDiffAt ℝ 2 c (coordinatePair v)).comp v
    coordinatePair.toContinuousLinearMap.contDiff.contDiffAt
  have ht : Tendsto (fun t => coordinatePair t) (𝓝 v) (𝓝 q) := by
    rw [← hv]
    exact coordinatePair.continuous.continuousAt
  have hroot' : ∀ᶠ p in 𝓝 v, originalNormalPhase F n (originalNormalLift c' p) = 0 := by
    filter_upwards [ht.eventually hroot] with p hp
    exact hp
  have hC' : originalNormalLift c' v = frameCenter g := by
    rw [hC]
    change (![c (coordinatePair v),v 0,v 1] : PhysicalSpace) = _
    simp only [hv]
    rw [show v = ![q.1,q.2] from coordinatePair_symm_eq _]
    rfl
  have hDY := coordinatePair_graph_first c q y (hc.differentiableAt (by norm_num))
  have hDZ := coordinatePair_graph_first c q z (hc.differentiableAt (by norm_num))
  have hLY : originalNormalLiftLinear c' v (coordinatePair.symm y) = frameY g := by
    rw [originalNormalLiftLinear_apply,hDY,frameY,hY]
    rfl
  have hDZ' : fderiv ℝ c q z = originalNullRealDt c q+g 3*originalNullRealDs c q := by
    have h : z = (0,1)+g 3 • y := by ext <;> simp [y,z]
    rw [h,map_add,map_smul]
    rfl
  have hLZ : originalNormalLiftLinear c' v (coordinatePair.symm z) = frameZ g := by
    rw [originalNormalLiftLinear_apply,hDZ,hDZ',frameZ,hZ]
    rfl
  have hP := originalNormal_root_second_identity (originalNormalPhase F n) c' v (coordinatePair.symm y)
    (coordinatePair.symm z) (originalNormalPhase_contDiff F n 2).contDiffAt hc' hroot'
  have hDir : fderiv ℝ (fderiv ℝ c) q z y = originalNullRealDt (originalNullRealDs c) q+
      g 3*originalNullRealDs (originalNullRealDs c) q := by
    let A := fderiv ℝ (fderiv ℝ c) q
    have hD : DifferentiableAt ℝ (fderiv ℝ c) q := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hp (w : OriginalRealNullParameters) : fderiv ℝ (originalNullRealDs c) q w = A w y := by
      simpa [originalNullRealDs,A,y] using
        (originalNormal_clm_apply_fderiv (fderiv ℝ c) (fun _ => y) q w hD (differentiableAt_const _))
    change A z y = fderiv ℝ (originalNullRealDs c) q (0,1)+g 3*fderiv ℝ (originalNullRealDs c) q (1,0)
    rw [hp,hp]
    have h : z = (0,1)+g 3 • y := by ext <;> simp [y,z]
    rw [h,map_add,map_smul]
    rfl
  rw [hC',hLY,hLZ,originalNormalPhase_dx,← normalSecondForm_eq_fderiv,
    coordinatePair_graph_second c q z y hc,hDir] at hP
  linarith only [hP]

theorem original_model_box_iff_frame_in_root_discs {k : ℕ} {F F₀ : CoefficientSpace k} {n N : ℕ}
    {r B γ H M δ Ca Cp τ : ℝ} {q : PhysicalSpace} {Bphys : PositiveFrame} {e : Fin 3 → ℝ}
    {a : ℝ} {b d : OriginalComplexNullParameters → ℂ}
    (h : OriginalModelBoxResult F F₀ n N r B γ H M δ Ca Cp τ q Bphys e a b d)
    (hH : 1 ≤ H) (hM : 0 < M) (hrγ : r*γ = 0)
    (p : OriginalRealNullParameters) (hp : p ∈ ball 0 (20*M)) (g : Fin 6 → ℝ)
    (hg : g 4 = (originalNullModelParameters γ p).1 ∧ g 5 = p.2) :
    originalNullFrameRows F n g ∧
    |g 2-originalNullModelCenter r B γ p.1 p.2| ≤ originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H M) ∧
    |g 3-γ*p.2| ≤ originalModelBoxSlopeRadius H ↔ g = originalModelBoxActualFrame r B γ b d p := by
  let R := originalModelBoxMiddleRadius M
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H M)
  let σ := originalModelBoxSlopeRadius H
  let v := originalNullModelParameters γ p
  let c := originalNullCartesianGraph r B γ b
  let s := originalModelBoxActualFrame r B γ b d p
  have hpR : p ∈ ball (0 : OriginalRealNullParameters) R :=
    ball_subset_ball (by dsimp [R,originalModelBoxMiddleRadius]; linarith) hp
  have hmaps (u : OriginalRealNullParameters) (hu : u ∈ ball 0 R) :
      originalNullRealEmbedding u ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [mem_ball,dist_zero_right,originalNullRealEmbedding_norm] using hu
  have hbox := h.normal_slope_on_neighborhood _ (hmaps _ hpR)
  have hReal (u : OriginalRealNullParameters) (hu : u ∈ ball 0 R) :
      (originalNullRealRestriction b u : ℂ) = b (originalNullRealEmbedding u) :=
    originalNullNormalRoot_real F n b r B γ R ρ (fun u hu =>
      ⟨(h.normal_slope_on_neighborhood u hu).2.2.1,(h.normal_slope_on_neighborhood u hu).1,
        (h.normal_slope_on_neighborhood u hu).2.2.2.1⟩) u hu
  have hRealD : (originalNullRealRestriction d p : ℂ) = d (originalNullRealEmbedding p) :=
    (h.real_sheet_coframe_admissibility p (ball_subset_closedBall hp)).2.1
  have hroot (u : OriginalRealNullParameters) (hu : originalNullCartesianParameters γ u ∈ ball 0 R) :
      originalNormalPhase F n ![c u,u.1,u.2] = 0 := by
    have hz := (h.normal_slope_on_neighborhood _ (hmaps _ hu)).1
    rw [originalNullNormalEquation_cartesian _ _ _ _ _ _ _ (hReal _ hu)] at hz
    have huu := cartesian_modelParameters_inverse γ u
    have he : (originalNullModelParameters γ (originalNullCartesianParameters γ u)).1 = u.1 := congrArg Prod.fst huu
    rw [he] at hz
    exact_mod_cast hz
  have hcv : ContDiffAt ℝ 2 c v := modelBox_graph_contDiffAt r B γ R b h.normal_analytic_middle p hpR
  have hroot' : ∀ᶠ t in 𝓝 v, originalNormalPhase F n ![c t,t.1,t.2] = 0 := by
    have hcont : ContinuousAt (originalNullCartesianParameters γ) v :=
      (originalNullCartesian_hasFDerivAt γ _).continuousAt
    have hs : originalNullCartesianParameters γ v ∈ ball 0 R := by
      rw [show v = originalNullModelParameters γ p from rfl,originalNullCartesianParameters_model]
      exact hpR
    filter_upwards [hcont (isOpen_ball.mem_nhds hs)] with t ht
    exact hroot t ht
  have hκ : originalNormalPhase F (n+1) ![c v,v.1,v.2] ≠ 0 := by
    have hK := (h.real_sheet_coframe_admissibility p (ball_subset_closedBall hp)).2.2.2.1
    change 1/(2*H) ≤ |originalNormalPhase F (n+1) ![c v,v.1,v.2]| at hK
    have hpos : 0 < 1/(2*H) := by positivity
    exact abs_pos.mp (hpos.trans_le hK)
  have hsNorm := originalModelBoxActualFrame_normalizes r B γ R b d h.normal_analytic_middle p hpR
  change s 0 = originalNullRealDs c v ∧ s 1 = originalNullRealDt c v+
    (γ*p.2+originalNullRealRestriction d p)*originalNullRealDs c v ∧
    s 3 = γ*p.2+originalNullRealRestriction d p at hsNorm
  have hsCenter : frameCenter s = ![c v,v.1,p.2] := by
    rw [show frameCenter s = ![s 2,s 4,s 5] from rfl,originalModelBoxActualFrame_center]
    simp [c,v,originalNullCartesianGraph]
  have hs₂ : s 2 = c v := by simpa [frameCenter] using congrFun hsCenter 0
  have hs₄ : s 4 = v.1 := by simpa [frameCenter] using congrFun hsCenter 1
  have hs₅ : s 5 = p.2 := by simpa [frameCenter] using congrFun hsCenter 2
  have hnEq := fun (u : Fin 6 → ℝ) => originalNullFrameRows_cartesian_graph_iff F n c v u hcv hroot' hκ
  constructor
  · rintro ⟨hgRows,hbBound,hdBound⟩
    have hroot₀ : originalNormalPhase F n ![g 2,v.1,p.2] = 0 := by
      simpa [frameCenter,v,hg.1,hg.2] using hgRows.1
    have hbEq := hbox.2.2.2.1 ((g 2-originalNullModelCenter r B γ p.1 p.2 : ℝ) : ℂ)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hbBound)
      (by rw [modelBox_realNormal_chart]; exact_mod_cast hroot₀)
    have hx := Complex.ofReal_injective (hbEq.trans (hReal p hpR).symm)
    have hx' : g 2 = c v := by
      change g 2-originalNullModelCenter r B γ p.1 p.2 = originalNullRealRestriction b p at hx
      rw [show c v = originalNullModelCenter r B γ p.1 p.2+originalNullRealRestriction b p by
        simp [c,v,originalNullCartesianGraph,originalNullModelGraph]]
      linarith
    obtain ⟨hy,hz,hnull⟩ := (hnEq g hx' hg.1 hg.2).mp hgRows
    have hdEq := hbox.2.2.2.2.2.2.2 ((g 3-γ*p.2 : ℝ) : ℂ)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hdBound)
      (by rw [originalNullSlopeEquation_cartesian b r B γ R hrγ h.normal_analytic_middle hReal p hpR,
          show γ*p.2+(g 3-γ*p.2)=g 3 by ring]; exact_mod_cast hnull)
    have hd' : g 3 = s 3 := by
      rw [hsNorm.2.2]
      have hh := Complex.ofReal_injective (hdEq.trans hRealD.symm)
      change g 3-γ*p.2 = originalNullRealRestriction d p at hh
      linarith
    ext i
    fin_cases i
    · exact hy.trans hsNorm.1.symm
    · change g 1 = s 1
      rw [hz,hd',hsNorm.2.1,hsNorm.2.2]
    · exact hx'.trans hs₂.symm
    · exact hd'
    · exact hg.1.trans hs₄.symm
    · exact hg.2.trans hs₅.symm
  · intro hs
    subst g
    change originalNullFrameRows F n s ∧ |s 2-originalNullModelCenter r B γ p.1 p.2| ≤ ρ ∧
      |s 3-γ*p.2| ≤ σ
    have hnull := (h.real_sheet_coframe_admissibility p (ball_subset_closedBall hp)).2.2.2.2.1
    have hnorm : s 3 = γ*p.2+originalNullRealRestriction d p := hsNorm.2.2
    refine ⟨(hnEq s hs₂ hs₄ hs₅).mpr ⟨hsNorm.1,by rw [hnorm,hsNorm.2.1],by rwa [hnorm]⟩,?_,?_⟩
    · have hb := hbox.2.2.1.le
      rw [← hReal p hpR,Complex.norm_real,Real.norm_eq_abs] at hb
      rw [hs₂,show c v = originalNullModelCenter r B γ p.1 p.2+originalNullRealRestriction b p by
        simp [c,v,originalNullCartesianGraph,originalNullModelGraph],add_sub_cancel_left]
      exact hb
    · have hd := hbox.2.2.2.2.2.2.1.le
      rw [← hRealD,Complex.norm_real,Real.norm_eq_abs] at hd
      rw [hnorm,add_sub_cancel_left]
      exact hd

end PaperI.FullParentCore
