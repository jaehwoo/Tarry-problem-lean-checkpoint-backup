import PaperILean.OriginalFullParentCoreRootBox
import PaperILean.OriginalFullParentCoreLiftedBuffer
import PaperILean.OriginalFullParentCorePacking

/-! The actual original phase, tangent chart, root discs and frame lift.
All paths and closures still refer to the same original parent phase. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric Filter PaperI.BoundedCharacteristic
open scoped Topology

theorem originalComp_tangentPoint (a g : Fin 6 → ℝ) :
    modelCenterChart (a 3) (tangentPoint a) (tangentPoint (originalUpperAffineComp a g)) = tangentPoint g := by
  ext
  · simp [modelCenterChart,tangentPoint,originalUpperAffineComp]
    ring
  · simp [modelCenterChart,tangentPoint,originalUpperAffineComp]

theorem originalComp_frameCenter (a g : Fin 6 → ℝ) :
    frameCenter (originalUpperAffineComp a g) = originalUpperAffineEval a (frameCenter g) := by
  ext i; fin_cases i <;> simp [frameCenter,originalUpperAffineComp,originalUpperAffineEval] <;> ring

theorem originalEval_hasFDerivAt (a : Fin 6 → ℝ) (x : PhysicalSpace) :
    HasFDerivAt (originalUpperAffineEval a) (frameLinearMap (originalUpperLinearMatrix a)) x := by
  have h := funext (originalUpperAffineEval_eq_affinePoint a)
  rw [h]
  exact hasFDerivAt_affinePoint _ _ _

theorem normalFirstForm_pullback {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (hn : 1 ≤ n)
    (a : Fin 6 → ℝ) (x u : PhysicalSpace) :
    normalFirstForm (originalUpperCoefficientPullback F a) n x u =
      normalFirstForm F n (originalUpperAffineEval a x) (frameLinearMap (originalUpperLinearMatrix a) u) := by
  rw [normalFirstForm_eq_fderiv,normalFirstForm_eq_fderiv]
  have hfun : originalNormalPhase (originalUpperCoefficientPullback F a) n =
      originalNormalPhase F n ∘ originalUpperAffineEval a :=
    funext (originalUpperCoefficientPullback_normal F a n hn)
  rw [hfun,(((originalNormalPhase_contDiff F n 2).differentiable (by norm_num) _).hasFDerivAt.comp x
    (originalEval_hasFDerivAt a x)).fderiv]
  rfl

theorem normalSecondForm_pullback {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (hn : 1 ≤ n)
    (a : Fin 6 → ℝ) (x u v : PhysicalSpace) :
    normalSecondForm (originalUpperCoefficientPullback F a) n x u v =
      normalSecondForm F n (originalUpperAffineEval a x) (frameLinearMap (originalUpperLinearMatrix a) u)
        (frameLinearMap (originalUpperLinearMatrix a) v) := by
  rw [normalSecondForm_eq_fderiv,normalSecondForm_eq_fderiv]
  let G := originalNormalPhase F n
  let G' := originalNormalPhase (originalUpperCoefficientPullback F a) n
  let L := frameLinearMap (originalUpperLinearMatrix a)
  let y := originalUpperAffineEval a x
  have hD : DifferentiableAt ℝ (fderiv ℝ G) y :=
    (((originalNormalPhase_contDiff F n 2).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD' : DifferentiableAt ℝ (fderiv ℝ G') x :=
    (((originalNormalPhase_contDiff (originalUpperCoefficientPullback F a) n 2).contDiffAt).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun z => fderiv ℝ G' z v) = (fun z => fderiv ℝ G z (L v)) ∘ originalUpperAffineEval a := by
    funext z
    rw [← normalFirstForm_eq_fderiv,Function.comp_apply,← normalFirstForm_eq_fderiv]
    exact normalFirstForm_pullback F n hn a z v
  have h₁ := originalNormal_clm_apply_fderiv (fderiv ℝ G') (fun _ => v) x u hD' (differentiableAt_const _)
  have h₂ := originalNormal_clm_apply_fderiv (fderiv ℝ G) (fun _ => L v) y (L u) hD (differentiableAt_const _)
  have h₁' : fderiv ℝ (fun z => fderiv ℝ G' z v) x u = fderiv ℝ (fderiv ℝ G') x u v := by simpa using h₁
  have h₂' : fderiv ℝ (fun z => fderiv ℝ G z (L v)) y (L u) = fderiv ℝ (fderiv ℝ G) y (L u) (L v) := by simpa using h₂
  have hC : DifferentiableAt ℝ (fun z => fderiv ℝ G z (L v)) y := hD.clm_apply (differentiableAt_const _)
  change fderiv ℝ (fderiv ℝ G') x u v = fderiv ℝ (fderiv ℝ G) y (L u) (L v)
  rw [← h₁',← h₂',he,(hC.hasFDerivAt.comp x (originalEval_hasFDerivAt a x)).fderiv]
  rfl

theorem originalNullFrameRows_pullback {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (hn : 1 ≤ n)
    (a g : Fin 6 → ℝ) : originalNullFrameRows (originalUpperCoefficientPullback F a) n g ↔
      originalNullFrameRows F n (originalUpperAffineComp a g) := by
  have hy : frameLinearMap (originalUpperLinearMatrix a) (frameY g) = frameY (originalUpperAffineComp a g) := by
    ext i
    fin_cases i <;> simp [frameLinearMap_apply,frameY,originalUpperLinearMatrix,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ,originalUpperAffineComp] <;> ring
  have hz : frameLinearMap (originalUpperLinearMatrix a) (frameZ g) = frameZ (originalUpperAffineComp a g) := by
    ext i
    fin_cases i <;> simp [frameLinearMap_apply,frameZ,originalUpperLinearMatrix,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ,originalUpperAffineComp] <;> ring
  unfold originalNullFrameRows
  rw [originalUpperCoefficientPullback_normal F a n hn,normalFirstForm_pullback F n hn,
    normalFirstForm_pullback F n hn,normalSecondForm_pullback F n hn,hy,hz,originalComp_frameCenter]

theorem originalUpperComp_cancel_left (a g : Fin 6 → ℝ) :
    originalUpperAffineComp a (relativeFrame a g) = g := by
  unfold relativeFrame
  rw [← originalUpperAffineComp_assoc,(originalUpperAffineComp_inv a).2]
  ext i
  fin_cases i <;> simp [originalUpperAffineComp]

theorem relativeFrame_affine_near_bound (a g : Fin 6 → ℝ) {H : ℝ} (hH : 0 ≤ H) (ha : ‖a‖ ≤ H) :
    ‖relativeFrame a g‖ ≤ (1+2*H+H^2)*dist g a := by
  let v := g-a
  have hv : ‖v‖ = dist g a := (dist_eq_norm _ _).symm
  have hh (i : Fin 6) : |v i| ≤ dist g a := by rw [← hv]; exact norm_le_pi_norm v i
  have hhA (i : Fin 6) : |a i| ≤ H := (norm_le_pi_norm a i).trans ha
  have hmul (i j : Fin 6) : |a i*v j| ≤ H*dist g a := by
    rw [abs_mul]
    exact mul_le_mul (hhA _) (hh _) (abs_nonneg _) hH
  have hAB : |a 0*a 3-a 1| ≤ H^2+H := by
    refine (abs_sub _ _).trans (add_le_add ?_ (hhA 1))
    rw [abs_mul,pow_two]
    exact mul_le_mul (hhA _) (hhA _) (abs_nonneg _) hH
  have hmul' : |(a 0*a 3-a 1)*v 5| ≤ (H^2+H)*dist g a := by
    rw [abs_mul]
    exact mul_le_mul hAB (hh _) (abs_nonneg _) (by positivity)
  have hcoeff : 0 ≤ (1+2*H+H^2)*dist g a := by positivity
  have hle : dist g a ≤ (1+2*H+H^2)*dist g a := by
    exact le_mul_of_one_le_left dist_nonneg (by nlinarith only [hH,sq_nonneg H])
  have hie (i : Fin 6) : |v i| ≤ (1+2*H+H^2)*dist g a := (hh i).trans hle
  apply (pi_norm_le_iff_of_nonneg hcoeff).mpr
  intro i
  fin_cases i
  · simpa [relativeFrame,originalUpperAffineComp,originalUpperAffineInv,v,sub_eq_add_neg,add_comm] using hie 0
  · have h := (abs_sub (v 1) (a 0*v 3)).trans (add_le_add (hh 1) (hmul 0 3))
    have he : relativeFrame a g 1 = v 1-a 0*v 3 := by
      simp [relativeFrame,originalUpperAffineComp,originalUpperAffineInv,v]
      ring
    change |relativeFrame a g 1| ≤ _
    rw [he]
    apply h.trans
    nlinarith only [mul_nonneg (sq_nonneg H) (dist_nonneg : 0 ≤ dist g a),mul_nonneg hH (dist_nonneg : 0 ≤ dist g a)]
  · have h := (abs_add (v 2-a 0*v 4) ((a 0*a 3-a 1)*v 5)).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hh 2) (hmul 0 4))) hmul')
    have he : relativeFrame a g 2 = v 2-a 0*v 4+(a 0*a 3-a 1)*v 5 := by
      simp [relativeFrame,originalUpperAffineComp,originalUpperAffineInv,v]
      ring
    change |relativeFrame a g 2| ≤ _
    rw [he]
    apply h.trans
    ring_nf
    exact le_rfl
  · simpa [relativeFrame,originalUpperAffineComp,originalUpperAffineInv,v,sub_eq_add_neg,add_comm] using hie 3
  · have h := (abs_sub (v 4) (a 3*v 5)).trans (add_le_add (hh 4) (hmul 3 5))
    have he : relativeFrame a g 4 = v 4-a 3*v 5 := by
      simp [relativeFrame,originalUpperAffineComp,originalUpperAffineInv,v]
      ring
    change |relativeFrame a g 4| ≤ _
    rw [he]
    apply h.trans
    nlinarith only [mul_nonneg (sq_nonneg H) (dist_nonneg : 0 ≤ dist g a),mul_nonneg hH (dist_nonneg : 0 ≤ dist g a)]
  · simpa [relativeFrame,originalUpperAffineComp,originalUpperAffineInv,v,sub_eq_add_neg,add_comm] using hie 5

def originalFrameModelParameters (γ : ℝ) (a : Fin 6 → ℝ) (p : Plane) : Plane :=
  originalNullCartesianParameters γ (modelCenterChart (a 3) (tangentPoint a) p)

def originalFrameModelChart (a : Fin 6 → ℝ) (r B γ : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (p : Plane) : Fin 6 → ℝ :=
  originalUpperAffineComp a (originalModelBoxActualFrame r B γ b d (originalFrameModelParameters γ a p))

theorem originalFrameModelChart_base (a : Fin 6 → ℝ) (r B γ : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (p : Plane) : tangentPoint (originalFrameModelChart a r B γ b d p) = p := by
  let w := originalFrameModelParameters γ a p
  let g := originalModelBoxActualFrame r B γ b d w
  have hcenter : tangentPoint g = originalNullModelParameters γ w := by
    have h := originalModelBoxActualFrame_center r B γ b d w
    exact Prod.ext (congrFun h 1) (congrFun h 2)
  have h := originalComp_tangentPoint a g
  rw [hcenter,show originalNullModelParameters γ w = modelCenterChart (a 3) (tangentPoint a) p from
    cartesian_modelParameters_inverse _ _] at h
  change modelCenterChart (a 3) (tangentPoint a) (tangentPoint (originalFrameModelChart a r B γ b d p)) =
    modelCenterChart (a 3) (tangentPoint a) p at h
  have h₂ := congrArg Prod.snd h
  have h₁ := congrArg Prod.fst h
  dsimp [modelCenterChart] at h₁ h₂
  have e₂ : (tangentPoint (originalFrameModelChart a r B γ b d p)).2 = p.2 := by linarith only [h₂]
  rw [e₂] at h₁
  exact Prod.ext (by linarith only [h₁]) e₂

theorem originalFrameModelChart_slope (a : Fin 6 → ℝ) (r B γ : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (p : Plane) : originalFrameModelChart a r B γ b d p 3 =
      a 3+actualSlope γ (originalNullRealRestriction d) (modelCenterChart (a 3) (tangentPoint a) p) := by
  rfl

theorem originalFrameModelChart_continuousOn (a : Fin 6 → ℝ) (r B γ R : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (hb : AnalyticOnNhd ℂ b (ball 0 R)) (hd : AnalyticOnNhd ℂ d (ball 0 R)) :
    ContinuousOn (originalFrameModelChart a r B γ b d) ((originalFrameModelParameters γ a) ⁻¹' ball 0 R) := by
  have hModel : Continuous (originalFrameModelParameters γ a) :=
    (continuous_iff_continuousAt.mpr fun p => (originalNullCartesian_hasFDerivAt γ p).continuousAt).comp
      (continuous_iff_continuousAt.mpr fun p => (modelCenterChart_hasFDerivAt (a 3) (tangentPoint a) p).continuousAt)
  have cB (p : Plane) (hp : p ∈ ball 0 R) := originalNullRestriction_analytic_contDiffAt b R hb hp
  have cS : ContinuousOn (originalNullRealDs (originalNullRealRestriction b)) (ball 0 R) := by
    intro p hp
    exact (((cB p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have cT : ContinuousOn (originalNullRealDt (originalNullRealRestriction b)) (ball 0 R) := by
    intro p hp
    exact (((cB p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have cD : ContinuousOn (originalNullRealRestriction d) (ball 0 R) := by
    intro p hp
    exact (originalNullRestriction_analytic_contDiffAt d R hd hp).continuousAt.continuousWithinAt
  have cB' : ContinuousOn (originalNullRealRestriction b) (ball 0 R) := fun p hp => (cB p hp).continuousAt.continuousWithinAt
  have hCorr : ContinuousOn (originalModelBoxCorrection b d) (ball 0 R) := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact cS
    · exact cT.add (cD.mul cS)
    · exact cB'
    · exact cD
    · exact continuousOn_const
    · exact continuousOn_const
  have continuousUpper : Continuous (fun u : (Fin 6 → ℝ) × (Fin 6 → ℝ) => originalUpperAffineComp u.1 u.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [originalUpperAffineComp] <;> fun_prop
  have hFlow : Continuous (fun p : Plane => originalNullModelFlow r B γ p.1 p.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [originalNullModelFlow,originalNullModelCenter,div_eq_mul_inv] <;> fun_prop
  have hFrame : ContinuousOn (fun p : Plane => originalUpperAffineComp a (originalModelBoxActualFrame r B γ b d p)) (ball 0 R) := by
    exact continuousUpper.continuousOn.comp (continuousOn_const.prodMk
      (continuousUpper.continuousOn.comp (hFlow.continuousOn.prodMk hCorr) (mapsTo_univ _ _))) (mapsTo_univ _ _)
  exact hFrame.comp hModel.continuousOn (by intro x hx; exact hx)

theorem originalFrameModelChart_local_uniqueness {k : ℕ} (F : CoefficientSpace k) {F₀ : CoefficientSpace k} {n N : ℕ}
    {r B γ H M δ Ca Cp τ : ℝ} {q : PhysicalSpace} {Bphys : PositiveFrame}
    {e : Fin 3 → ℝ} {aStop : ℝ} {b d : OriginalComplexNullParameters → ℂ}
    (a : Fin 6 → ℝ) (h : OriginalModelBoxResult (originalUpperCoefficientPullback F a)
      F₀ n N r B γ H M δ Ca Cp τ q Bphys e aStop b d)
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hM : 0 < M) (hrγ : r*γ = 0)
    (y : Plane) (hy : originalFrameModelParameters γ a y ∈ ball 0 (20*M)) :
    ∀ᶠ g in 𝓝 (originalFrameModelChart a r B γ b d y), originalNullFrameRows F n g →
      originalFrameModelParameters γ a (tangentPoint g) ∈ ball 0 (20*M) →
      g = originalFrameModelChart a r B γ b d (tangentPoint g) := by
  let w := originalFrameModelParameters γ a y
  let p := originalFrameModelChart a r B γ b d y
  let v := fun g => originalFrameModelParameters γ a (tangentPoint g)
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H M)
  let σ := originalModelBoxSlopeRadius H
  have hv (g : Fin 6 → ℝ) : tangentPoint (relativeFrame a g) = originalNullModelParameters γ (v g) := by
    rw [show originalNullModelParameters γ (v g) = modelCenterChart (a 3) (tangentPoint a) (tangentPoint g) from
      cartesian_modelParameters_inverse _ _]
    have hTang := originalComp_tangentPoint a (relativeFrame a g)
    rw [originalUpperComp_cancel_left] at hTang
    exact hTang.symm
  have hpv : v p = w := by simp [v,p,originalFrameModelChart_base,w]
  have hpRel : relativeFrame a p = originalModelBoxActualFrame r B γ b d w := by
    change relativeFrame a p = originalModelBoxActualFrame r B γ b d (originalFrameModelParameters γ a y)
    unfold relativeFrame p originalFrameModelChart
    rw [← originalUpperAffineComp_assoc,(originalUpperAffineComp_inv a).1]
    ext i; fin_cases i <;> simp [originalUpperAffineComp]
  have hpR : w ∈ ball (0 : Plane) (originalModelBoxMiddleRadius M) :=
    ball_subset_ball (by unfold originalModelBoxMiddleRadius; linarith) hy
  have hpR' : originalNullRealEmbedding w ∈ ball (0 : OriginalComplexNullParameters) (originalModelBoxMiddleRadius M) := by
    simpa only [mem_ball,dist_zero_right,originalNullRealEmbedding_norm] using hpR
  have hRoot := h.normal_slope_on_neighborhood _ hpR'
  obtain ⟨hb,hd,_,_,_⟩ := h.real_sheet_coframe_admissibility w (ball_subset_closedBall hy)
  let eb := fun g => (relativeFrame a g) 2-originalNullModelCenter r B γ (v g).1 (v g).2
  let ed := fun g => (relativeFrame a g) 3-γ*(v g).2
  have hb' : eb p = originalNullRealRestriction b w := by
    change (relativeFrame a p) 2-originalNullModelCenter r B γ (v p).1 (v p).2 = _
    rw [hpv,hpRel]
    simp [originalModelBoxActualFrame,originalUpperAffineComp,originalNullModelFlow,originalModelBoxCorrection]
  have hd' : ed p = originalNullRealRestriction d w := by
    change (relativeFrame a p) 3-γ*(v p).2 = _
    rw [hpv,hpRel]
    simp [originalModelBoxActualFrame,originalUpperAffineComp,originalNullModelFlow,originalModelBoxCorrection]
  have hEb : |eb p| < ρ := by
    rw [hb',← Real.norm_eq_abs,← Complex.norm_real,hb]
    exact hRoot.2.2.1
  have hEd : |ed p| < σ := by
    rw [hd',← Real.norm_eq_abs,← Complex.norm_real,hd]
    exact hRoot.2.2.2.2.2.2.1
  have hvCont : Continuous v := by
    unfold v originalFrameModelParameters modelCenterChart tangentPoint originalNullCartesianParameters
    simp only [div_eq_mul_inv]
    fun_prop
  have hbCont : Continuous eb := by
    unfold eb originalNullModelCenter
    simp [relativeFrame,originalUpperAffineComp,originalUpperAffineInv,div_eq_mul_inv]
    fun_prop
  have hdCont : Continuous ed := by
    unfold ed
    simp [relativeFrame,originalUpperAffineComp,originalUpperAffineInv]
    fun_prop
  have he₁ := hbCont.continuousAt.abs.eventually_lt (continuousAt_const (y := ρ)) hEb
  have he₂ := hdCont.continuousAt.abs.eventually_lt (continuousAt_const (y := σ)) hEd
  filter_upwards [he₁,he₂] with g hbg hdg hrows hparam
  have hr : originalNullFrameRows (originalUpperCoefficientPullback F a) n (relativeFrame a g) := by
    rw [originalNullFrameRows_pullback F n hn a,originalUpperComp_cancel_left]
    exact hrows
  have he := (original_model_box_iff_frame_in_root_discs h hH hM hrγ (v g) hparam (relativeFrame a g)
    ⟨congrArg Prod.fst (hv g),congrArg Prod.snd (hv g)⟩).mp ⟨hr,hbg.le,hdg.le⟩
  change g = originalUpperAffineComp a (originalModelBoxActualFrame r B γ b d (v g))
  rw [← he,originalUpperComp_cancel_left]

theorem originalFrameModelChart_uniform_entry {k : ℕ} (F : CoefficientSpace k) {F₀ : CoefficientSpace k} {n N : ℕ}
    {r B γ H M δ Ca Cp τ : ℝ} {q : PhysicalSpace} {Bphys : PositiveFrame}
    {e : Fin 3 → ℝ} {aStop : ℝ} {b d : OriginalComplexNullParameters → ℂ}
    (a g : Fin 6 → ℝ) (h : OriginalModelBoxResult (originalUpperCoefficientPullback F a)
      F₀ n N r B γ H (1+M) δ Ca Cp τ q Bphys e aStop b d)
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hM : 0 ≤ M) (hrγ : r*γ = 0)
    (hr : |r| ≤ H) (hB : |B| ≤ H) (hγ : |γ| ≤ H) (ha : ‖a‖ ≤ H) (hg : originalNullFrameRows F n g) :
    let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
    let σ := originalModelBoxSlopeRadius H
    let ε := min 1 (min (ρ/(1+3*H+H^2)) (σ/(1+H)))
    let R := 20*(1+M)
    let p := tangentPoint g
    let t := originalFrameModelParameters γ a p
    dist g a < ε/(1+2*H+H^2) → ‖t‖+M < R ∧ g = originalFrameModelChart a r B γ b d p := by
  dsimp only
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
  let σ := originalModelBoxSlopeRadius H
  let ε := min 1 (min (ρ/(1+3*H+H^2)) (σ/(1+H)))
  let R := 20*(1+M)
  let p := tangentPoint g
  let t := originalFrameModelParameters γ a p
  let z := relativeFrame a g
  intro hgclose
  have hDen : 0 < 1+2*H+H^2 := by positivity
  have hG : ‖z‖ < ε := (relativeFrame_affine_near_bound a g (by linarith) ha).trans_lt
    (by simpa only [mul_comm (1+2*H+H^2)] using (lt_div_iff₀ hDen).mp hgclose)
  have hε : ε ≤ 1 := min_le_left _ _
  have hεb : ε ≤ ρ/(1+3*H+H^2) := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ σ/(1+H) := (min_le_right _ _).trans (min_le_right _ _)
  have hzi (i : Fin 6) : |z i| ≤ ε := (norm_le_pi_norm z i).trans hG.le
  have hzi' (i : Fin 6) : |z i| ≤ 1 := (hzi i).trans hε
  have hz : tangentPoint z = modelCenterChart (a 3) (tangentPoint a) p := by
    have hc := originalComp_tangentPoint a z
    change modelCenterChart (a 3) (tangentPoint a) (tangentPoint (originalUpperAffineComp a (relativeFrame a g))) =
      _ at hc
    rw [originalUpperComp_cancel_left] at hc
    exact hc.symm
  have ht : t = (z 4-γ*(z 5)^2/2,z 5) := by
    change originalNullCartesianParameters γ (modelCenterChart (a 3) (tangentPoint a) p) = _
    rw [← hz]
    rfl
  have h2 (s : ℝ) (hs : |s| ≤ 1) : |s^2| ≤ |s| := by
    rw [pow_two,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  have hγt : |γ*(z 5)^2/2| ≤ H*ε/2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hγ ((h2 _ (hzi' 5)).trans (hzi 5)) (abs_nonneg _) (by linarith)) (by norm_num)
  have ht₁ : |t.1| ≤ (1+H/2)*ε := by
    rw [ht]
    have h := (abs_sub _ _).trans (add_le_add (hzi 4) hγt)
    change |z 4-γ*(z 5)^2/2| ≤ _
    linarith only [h]
  have ht₂ : |t.2| ≤ ε := by rw [ht]; exact hzi 5
  have ht₂' : |t.2| ≤ 1 := ht₂.trans hε
  have hE : 0 ≤ ε := (abs_nonneg _).trans ht₂
  have hσ : σ ≤ 1 := by
    change 1/(16*H^2) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < 16*H^2)).mpr
    nlinarith
  have hsmall : (1+H)*ε ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+H)).mp hεd
    simpa only [mul_comm (1+H)] using h.trans hσ
  have hOne : |t.1| ≤ 1 := ht₁.trans (by nlinarith only [hsmall,mul_nonneg (show 0 ≤ H by linarith) hE])
  have htInside : ‖t‖+M < R := by
    have hmax : ‖t‖ ≤ 1 := max_le hOne ht₂'
    dsimp [R]
    linarith only [hM,hmax]
  have hbterm : |originalNullModelCenter r B γ t.1 t.2| ≤ (3*H+H^2)*ε := by
    have hA : |r*t.1^2/2| ≤ H*(1+H/2)*ε/2 := by
      rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_mul]
      have he := mul_le_mul hr ((h2 _ hOne).trans ht₁) (abs_nonneg _) (by linarith : 0 ≤ H)
      have hh := div_le_div_of_nonneg_right he (by norm_num : 0 ≤ (2:ℝ))
      nlinarith only [hh]
    have hC : |B*t.1*t.2| ≤ H*ε := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul ((mul_le_mul hB hOne (abs_nonneg _) (by linarith)).trans_eq (mul_one H))
        ht₂ (abs_nonneg _) (by linarith)
    have hD : |B*γ*t.2^3/6| ≤ H^2*ε/6 := by
      rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ)),abs_mul,abs_mul,abs_pow]
      have hpow : |t.2|^3 ≤ |t.2| := by
        rw [show |t.2|^3 = |t.2|^2*|t.2| by ring]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht₂')
      have hprod : |B| * |γ| ≤ H^2 := by
        simpa only [pow_two] using (mul_le_mul hB hγ (abs_nonneg γ) (by linarith : 0 ≤ H))
      exact div_le_div_of_nonneg_right (mul_le_mul hprod (hpow.trans ht₂) (pow_nonneg (abs_nonneg _) 3)
        (sq_nonneg H)) (by norm_num)
    unfold originalNullModelCenter
    have h := (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hA hC)) hD)
    nlinarith only [h,mul_nonneg (show 0 ≤ H by linarith) hE,mul_nonneg (sq_nonneg H) hE]
  have hp' : t ∈ ball (0 : Plane) R := by rw [mem_ball,dist_zero_right]; linarith only [htInside,hM]
  have hrRows : originalNullFrameRows (originalUpperCoefficientPullback F a) n z := by
    rw [originalNullFrameRows_pullback F n hn a]
    change originalNullFrameRows F n (originalUpperAffineComp a (relativeFrame a g))
    rwa [originalUpperComp_cancel_left]
  have hzd : |z 3-γ*t.2| ≤ σ := by
    have hmul : |γ*t.2| ≤ H*ε := by
      rw [abs_mul]
      exact mul_le_mul hγ ht₂ (abs_nonneg _) (by linarith)
    have h := (abs_sub (z 3) (γ*t.2)).trans (add_le_add (hzi 3) hmul)
    have hS := (le_div_iff₀ (by positivity : 0 < 1+H)).mp hεd
    linarith only [h,hS]
  have hzb : |z 2-originalNullModelCenter r B γ t.1 t.2| ≤ ρ := by
    have h := (abs_sub _ _).trans (add_le_add (hzi 2) hbterm)
    have hR := (le_div_iff₀ (by positivity : 0 < 1+3*H+H^2)).mp hεb
    linarith only [h,hR]
  have hbase : tangentPoint z = originalNullModelParameters γ t := by
    rw [hz,show originalNullModelParameters γ t = modelCenterChart (a 3) (tangentPoint a) p from
      cartesian_modelParameters_inverse _ _]
  have he := (original_model_box_iff_frame_in_root_discs h hH (by linarith) hrγ t hp' z
    ⟨congrArg Prod.fst hbase,congrArg Prod.snd hbase⟩).mp ⟨hrRows,hzb,hzd⟩
  refine ⟨htInside,?_⟩
  change g = originalUpperAffineComp a (originalModelBoxActualFrame r B γ b d t)
  rw [← he,originalUpperComp_cancel_left]

end PaperI.FullParentCore
