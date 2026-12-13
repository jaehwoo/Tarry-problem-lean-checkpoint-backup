import PaperILean.OriginalFullParentCoreMargins

/-! The absolute original frame size is used only to enter a selected
lift from its ambient closure. Conditioning and the model defect are kept
in the normalized, relative coordinates used by I874. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric PaperI.BoundedCharacteristic

def CoreInnerModelWithAbsoluteBound {k : ℕ} (D : CoreModelDatum k) (F : CoefficientSpace k)
    (n : ℕ) (H T δ : ℝ) (g : Fin 6 → ℝ) : Prop :=
  let J := originalUpperCoefficientPullback F g
  ‖g‖≤T ∧ originalNullFrameRows F n g ∧ D.conditioned n H ∧
  coefficientEuclideanNorm (J-D.phase)≤δ ∧ originalNormalPhase J (n+1) 0≠0 ∧
  normalSecondForm J n 0 ![0,0,1] ![0,1,0]≠0

theorem originalFrameModelChart_uniform_entry_absolute {k : ℕ} (F : CoefficientSpace k)
    {F₀ : CoefficientSpace k} {n N : ℕ} {r B γ H T M δ Ca Cp τ : ℝ} {q : PhysicalSpace}
    {Bphys : PositiveFrame} {e : Fin 3 → ℝ} {aStop : ℝ} {b d : OriginalComplexNullParameters → ℂ}
    (a g : Fin 6 → ℝ) (h : OriginalModelBoxResult (originalUpperCoefficientPullback F a)
      F₀ n N r B γ H (1+M) δ Ca Cp τ q Bphys e aStop b d)
    (hn : 1≤n) (hH : 1≤H) (hT : 0≤T) (hM : 0≤M) (hrγ : r*γ=0)
    (hr : |r|≤H) (hB : |B|≤H) (hγ : |γ|≤H) (ha : ‖a‖≤T) (hg : originalNullFrameRows F n g) :
    let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
    let σ := originalModelBoxSlopeRadius H
    let ε := min 1 (min (ρ/(1+3*H+H^2)) (σ/(1+H)))
    let p := tangentPoint g
    let t := originalFrameModelParameters γ a p
    dist g a < ε/((1+2*H+H^2)*(1+2*T+T^2)) → ‖t‖+M<20*(1+M) ∧ g=originalFrameModelChart a r B γ b d p := by
  dsimp only
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
  let σ := originalModelBoxSlopeRadius H
  let ε := min 1 (min (ρ/(1+3*H+H^2)) (σ/(1+H)))
  let z := relativeFrame a g
  let t := originalFrameModelParameters γ a (tangentPoint g)
  intro hDist
  have hDen : 0<1+2*T+T^2 := by positivity
  have hH' : 0<1+2*H+H^2 := by positivity
  have hz : ‖z‖<ε/(1+2*H+H^2) := (relativeFrame_affine_near_bound a g hT ha).trans_lt (by
    have ht : dist g a < (ε/(1+2*H+H^2))/(1+2*T+T^2) := by rwa [div_div]
    simpa only [mul_comm (1+2*T+T^2)] using (lt_div_iff₀ hDen).mp ht)
  have hBase := originalComp_tangentPoint a z
  change modelCenterChart (a 3) (tangentPoint a) (tangentPoint (originalUpperAffineComp a (relativeFrame a g))) =
    tangentPoint z at hBase
  rw [originalUpperComp_cancel_left] at hBase
  have hZ : originalNullModelParameters γ t = tangentPoint z := by
    change originalNullModelParameters γ (originalNullCartesianParameters γ
      (modelCenterChart (a 3) (tangentPoint a) (tangentPoint g))) = _
    rwa [cartesian_modelParameters_inverse]
  have hP : originalNullCartesianParameters γ (tangentPoint z) = t := by rw [← hZ,originalNullCartesianParameters_model]
  have hRows : originalNullFrameRows (originalUpperCoefficientPullback F a) n z := by
    rw [originalNullFrameRows_pullback F n hn a]
    change originalNullFrameRows F n (originalUpperAffineComp a (relativeFrame a g))
    rwa [originalUpperComp_cancel_left]
  have hZero : originalUpperCoefficientPullback (originalUpperCoefficientPullback F a) 0 = originalUpperCoefficientPullback F a := by
    rw [originalUpperCoefficientPullback_comp]
    have he : originalUpperAffineComp a 0 = a := by ext i; fin_cases i <;> simp [originalUpperAffineComp]
    rw [he]
  have h' : OriginalModelBoxResult (originalUpperCoefficientPullback (originalUpperCoefficientPullback F a) 0)
      F₀ n N r B γ H (1+M) δ Ca Cp τ q Bphys e aStop b d := by rwa [hZero]
  have hN : dist z 0 < ε/(1+2*H+H^2) := by
    rw [dist_zero_right]
    exact hz
  obtain ⟨hT',hF⟩ := originalFrameModelChart_uniform_entry (originalUpperCoefficientPullback F a) 0 z h'
    hn hH hM hrγ hr hB hγ (by simpa using (zero_le_one.trans hH)) hRows hN
  have hModel : originalFrameModelParameters γ 0 (tangentPoint z) = t := by
    simpa [originalFrameModelParameters,modelCenterChart,tangentPoint] using hP
  rw [hModel] at hT'
  refine ⟨hT',?_⟩
  have hF' : z=originalModelBoxActualFrame r B γ b d t := by
    unfold originalFrameModelChart at hF
    rw [hModel] at hF
    convert hF using 1
    ext i; fin_cases i <;> simp [originalUpperAffineComp]
  change g = originalUpperAffineComp a (originalModelBoxActualFrame r B γ b d t)
  rw [← hF']
  exact (originalUpperComp_cancel_left a g).symm

theorem actual_core_closure_buffer_absolute {k : ℕ} {n N : ℕ}
    (F : CoefficientSpace k) (A E : Set (Fin 6 → ℝ)) (H T M δ Ca : ℝ) (hn : 1≤n)
    (hH : 1≤H) (hT : 0≤T) (hM : 0≤M) (hδ : modelBoxRateFactor k n Ca H (1+M)*δ≤1)
    (hA : ∀ g ∈ A, originalNullFrameRows F n g ∧ ‖g‖≤T ∧
      ∃ (D : CoreModelDatum k) (Cp τ a : ℝ) (q : PhysicalSpace) (C : PositiveFrame) (e : Fin 3 → ℝ)
        (b d : OriginalComplexNullParameters → ℂ),
        D.conditioned n H ∧ OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n N
          D.r D.B D.gamma H (1+M) δ Ca Cp τ q C e a b d ∧
          ∀ p, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
            originalFrameModelChart g D.r D.B D.gamma b d p ∈ E) :
    ∀ p ∈ closure A, p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M := by
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
  let σ := originalModelBoxSlopeRadius H
  let ε := min 1 (min (ρ/(1+3*H+H^2)) (σ/(1+H)))
  have hρ : 0<ρ := by
    have hL : 1≤originalModelBoxNormalBound k n H (1+M) :=
      originalModelBoxPolynomialBound_one_le k (n+2) H _ hH (by unfold originalModelBoxOuterRadius; linarith)
    unfold ρ originalModelBoxNormalRadius
    positivity
  have hσ : 0<σ := by unfold σ originalModelBoxSlopeRadius; positivity
  have hε : 0<ε := by dsimp [ε]; positivity
  apply lifted_closure_buffer_from_open_witnesses
  refine ⟨ε/((1+2*H+H^2)*(1+2*T+T^2)),by positivity,?_⟩
  intro g hg p hp
  obtain ⟨_,hgT,D,Cp,τ,a,q,C,e,b,d,hCond,hData,hOuter⟩ := hA g hg
  obtain ⟨hrγ,hr,hB,hγ,_⟩ := hCond
  have hRow : originalNullFrameRows F n p :=
    closure_minimal (fun t ht => (hA t ht).1) (original_core_frame_rows_closed F n) hp.2
  obtain ⟨hEnter,hLift⟩ := originalFrameModelChart_uniform_entry_absolute F g p hData hn hH hT hM hrγ hr hB hγ hgT hRow hp.1
  have hp' : originalFrameModelParameters D.gamma g (tangentPoint p) ∈ ball 0 (20*(1+M)) := by
    rw [mem_ball,dist_zero_right]
    linarith only [hEnter,hM]
  refine ⟨hLift ▸ hOuter (tangentPoint p) hp',?_⟩
  have hb : AnalyticOnNhd ℂ b (ball 0 (20*(1+M))) := hData.normal_analytic_middle.mono
    (ball_subset_ball (by unfold originalModelBoxMiddleRadius; linarith))
  have hd : AnalyticOnNhd ℂ d (ball 0 (20*(1+M))) := by
    have hγt : AnalyticOnNhd ℂ (fun p : OriginalComplexNullParameters => (D.gamma : ℂ)*p.2) (ball 0 (20*(1+M))) :=
      analyticOnNhd_const.mul analyticOnNhd_snd
    convert hData.analytic_slope.sub hγt using 1
    funext t
    simp only [Pi.sub_apply,originalModelBoxComplexD]
    ring
  have hη (q : Plane) (hq : q ∈ ball (0 : Plane) (20*(1+M))) : |originalNullRealRestriction d q|≤1 := by
    have hh := original_model_box_rate_bounds hData hγ hδ (originalNullModelParameters D.gamma q)
    rw [originalNullCartesianParameters_model] at hh
    exact (hh hq).1
  exact lifted_model_chart_buffer D.gamma (20*(1+M)) M (g 3) hM (originalNullRealRestriction d) hη
    (tangentPoint g) (originalFrameModelChart g D.r D.B D.gamma b d)
    (originalFrameModelChart_continuousOn _ _ _ _ _ _ _ hb hd) (fun q hq => hOuter q hq)
    (originalFrameModelChart_local_uniqueness F g hData hn hH (by linarith) hrγ)
    (fun q _ => originalFrameModelChart_slope _ _ _ _ _ _ q) hLift hEnter.le

end PaperI.FullParentCore
