import PaperILean.Nov17GaussActualNearModel

/-! On the same retained chart the canonical atlas roots, composed with the
fixed original lift at one endpoint, give the literal original scalar germ. -/

noncomputable section
namespace PaperI.GaussWidths
open Set Filter GaussAtlas StrongAtlasActualConstantColumn
open scoped Topology ContDiff

private theorem gaussFrame_origin_coords {k n : ℕ} (F : CoefficientSpace k)
    (a w : OriginalGaussPlane) :
    let g := originalGaussLiftFrame (n:=n) F a w
    (∀ t : OriginalGaussPlane, originalGaussParameterTranslate g t=a+t) ∧
      originalGaussRootTransport g 0 0=w ∧
      originalUpperAffineEval g 0=gaussRootPhysicalPoint a w := by
  intro g
  refine ⟨?_,?_,?_⟩
  · intro t
    ext i; fin_cases i <;> simp [originalGaussParameterTranslate,g,originalGaussLiftFrame,originalGaussNormalFrame,add_comm]
  · ext i; fin_cases i <;> simp [originalGaussRootTransport,g,originalGaussLiftFrame,originalGaussNormalFrame]
  · ext i; fin_cases i <;> simp [originalUpperAffineEval,gaussRootPhysicalPoint,g,originalGaussLiftFrame,originalGaussNormalFrame]

theorem actual_gauss_scalar_germ_in_normalized_lift {k n : ℕ} (hn : 1≤n)
    (F : CoefficientSpace k) (V : Set OriginalGaussPlane) (hV : IsOpen V)
    (b : OriginalGaussPlane→OriginalGaussPlane) (hb : ContinuousOn b V)
    (hReg : ∀ a∈V, b a∈originalGaussRegularRootSet F n (a 0) (a 1))
    (a : OriginalGaussPlane) (ha : a∈V)
    (hκ : gaussRootNormalPivot F n a (b a)≠0) (hr : gaussRootFirstCurvature F n a (b a)≠0) :
    let g := originalGaussLiftFrame (n:=n) F a (b a)
    let J := stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)
    J∈physicalGaussSlice k n →
    ∀ r : ℕ,
      (fun t => gaussScalarInSeed r (selectedPhysicalGraph k n) (selectedGaussInverse k n) id (J,t))
      =ᶠ[𝓝 (0:OriginalGaussPlane)] fun t =>
        actualGaussScalar F b r (a+t) - if r=0 then actualGaussScalar F b 0 a else 0 := by
  intro g J hJ r
  let D := originalUpperCoefficientPullback F g
  let C := selectedPhysicalGraph k n
  let Y := selectedGaussInverse k n
  let c : Tangent→ℝ := fun v => C (J,v)
  let v : Tangent→Tangent := fun t => sectionGaussY Y J t
  let w : Tangent→OriginalGaussPlane := fun t => ![c (v t),Y (J,t)]
  obtain ⟨hP,hR⟩ := actual_gauss_lift_raw_pivots hn F a (b a) (hReg a ha) hκ hr
  have hjP : normalPivotLinear k n J≠0 := hP ▸ hκ
  have hEqκ : normalEquation k (n+1) ((J,0),0)≠0 := by rwa [← normalPivotLinear_apply]
  obtain ⟨hC0,hCs,hCR,hCU⟩ :=
    selectedPhysicalGraph_at_normalized k n 2 (by decide) J (physicalGaussSlice_root J hJ) hEqκ
  have hCs' : ContDiffAt ℝ 2 C (J,0) := by exact_mod_cast hCs
  obtain ⟨hCy,hCr⟩ := graph_curvature_eq_raw J C hJ hCs' hC0 hCR hjP
  have hCr' : fderiv ℝ (graphDy C J) 0 yDirection≠0 := by rwa [hCr,← hR]
  obtain ⟨hY0,hYs,hYR,_⟩ := selectedGaussInverse_at_normalized k n 1 (by decide) J hCs hCy hCr'
  have hI : ContinuousAt (fun t : Tangent => (J,t)) 0 := continuousAt_const.prodMk continuousAt_id
  have hc := hCs'.comp 0 (contDiffAt_const.prodMk contDiffAt_id :
    ContDiffAt ℝ 2 (fun t : Tangent => (J,t)) 0)
  have hY : ContinuousAt (fun t : Tangent => Y (J,t)) 0 := hYs.continuousAt.comp hI
  have hv0 : v 0=0 := by
    ext i; fin_cases i <;> simp [v,sectionGaussY,Y,hY0]
  have hv : ContinuousAt v 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact hY
    · exact (continuous_apply 1).continuousAt
  have hvc : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hv0] using hv
  have hw : ContinuousAt w 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · change ContinuousAt (c ∘ v) 0
      exact (show ContinuousAt c (v 0) from hv0.symm ▸ hc.continuousAt).comp hv
    · exact hY
  have hw0 : w 0=0 := by
    ext i; fin_cases i <;> simp [w,c,hv0,C,Y,hC0,hY0]
  have hRoot : ∀ᶠ u in 𝓝 (0:Tangent), originalNormalPhase D n (originalNormalLift c u)=0 := by
    filter_upwards [hI.tendsto.eventually hCR] with u hu
    rw [← stoppedAtlasCoefficients_normal]
    exact hu
  have hRootAt : ∀ᶠ u in 𝓝 (0:Tangent), ∀ᶠ t in 𝓝 u,
      originalNormalPhase D n (originalNormalLift c t)=0 := eventually_eventually_nhds.mpr hRoot
  have hcDiff : ∀ᶠ u in 𝓝 (0:Tangent), DifferentiableAt ℝ c u :=
    ((show ContDiffAt ℝ 2 c 0 from hc).eventually (by decide)).mono
      (fun _ h => h.differentiableAt (by norm_num))
  have hEq : ∀ᶠ t in 𝓝 (0:Tangent), originalGaussParameterEquations D n (t,w t)=0 := by
    filter_upwards [hvc.eventually hRoot,hvc.eventually hRootAt,hvc.eventually hcDiff,
      hI.tendsto.eventually hYR] with t hrt hrat hct hYt
    rw [originalGaussParameterEquations_apply]
    ext i
    fin_cases i
    · exact hrt
    · have h := originalNormal_root_first_equation (originalNormalPhase D n) c (v t) yDirection
        (((originalNormalPhase_contDiff D n 1).differentiable (by simp)).differentiableAt) hct hrat
      have hcY : fderiv ℝ c (v t) yDirection=t 0 := hYt
      have hvec : (![0,yDirection 0,yDirection 1] : PhysicalSpace)=![0,1,0] := by
        ext j; fin_cases j <;> simp [yDirection]
      rw [hcY,hvec] at h
      change fderiv ℝ (originalNormalPhase D n) (originalNormalLift c (v t)) ![0,1,0] +
        t 0 * fderiv ℝ (originalNormalPhase D n) (originalNormalLift c (v t)) ![1,0,0]=0
      rw [add_comm]
      exact h
  obtain ⟨htrans,hc0,hg0⟩ := gaussFrame_origin_coords (n:=n) F a (b a)
  let a' : Tangent→OriginalGaussPlane := fun t => originalGaussParameterTranslate g t
  let w' : Tangent→OriginalGaussPlane := fun t => originalGaussRootTransport g t (w t)
  have ha0 : a' 0=a := by rw [show a' 0=originalGaussParameterTranslate g 0 from rfl,htrans,add_zero]
  have hw'0 : w' 0=b a := by rw [show w' 0=originalGaussRootTransport g 0 (w 0) from rfl,hw0,hc0]
  have hap : ContinuousAt a' 0 := by
    have he : a'=fun t => a+t := funext htrans
    rw [he]
    exact continuousAt_const.add continuousAt_id
  have hwp : ContinuousAt w' 0 := by
    have h0 : ContinuousAt (fun t : Tangent => w t 0) 0 := (continuous_apply 0).continuousAt.comp hw
    have h1 : ContinuousAt (fun t : Tangent => w t 1) 0 := (continuous_apply 1).continuousAt.comp hw
    have h2 : ContinuousAt (fun t : Tangent => t 1) 0 := (continuous_apply 1).continuousAt
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact ((h0.add (continuousAt_const.mul h1)).add (continuousAt_const.mul h2)).add continuousAt_const
    · exact (h1.add (continuousAt_const.mul h2)).add continuousAt_const
  have hpair : Tendsto (fun t => (a' t,w' t)) (𝓝 (0:Tangent)) (𝓝 (a,b a)) := by
    simpa only [ContinuousAt,ha0,hw'0] using (hap.prodMk hwp)
  have hta : Tendsto a' (𝓝 (0:Tangent)) (𝓝[V] a) := by
    have hh : Tendsto a' (𝓝 (0:Tangent)) (𝓝 a) := by rwa [ContinuousAt,ha0] at hap
    rw [nhdsWithin_eq_nhds.mpr (hV.mem_nhds ha)]
    exact hh
  obtain ⟨e,_,_,_,huniq,hagree⟩ :=
    originalGauss_selected_local_extension F n V b a ha (hb a ha) hReg
  have hSame : ∀ᶠ t in 𝓝 (0:Tangent), w' t=b (a' t) := by
    filter_upwards [hpair.eventually huniq,hta.eventually hagree,hEq] with t hu he hq
    have hOrig : originalGaussParameterEquations F n (a' t,w' t)=0 := by
      rw [← originalGauss_equations_fixed_frame F hn g t (w t)]
      exact hq
    exact (hu hOrig).trans he.symm
  filter_upwards [hSame] with t ht
  have hs : a' t=a+t := htrans t
  have hx : originalUpperAffineEval g (originalNormalLift c (v t)) =
      gaussRootPhysicalPoint (a' t) (w' t) := rfl
  change normalValue k J r (originalNormalLift c (v t)) =
    actualGaussScalar F b r (a+t) - if r=0 then actualGaussScalar F b 0 a else 0
  rw [stoppedAtlasCoefficients_normal]
  by_cases hr' : r=0
  · subst r
    have hzero (E : CoefficientSpace k) (p : PhysicalSpace) : originalNormalPhase E 0 p=phase E p := by
      rw [originalNormalPhase_eq_eval]
      exact eval_coefficientPolynomial _ _
    have hpoint : (![g 2,g 4,g 5] : PhysicalSpace)=gaussRootPhysicalPoint a (b a) := by
      simpa [originalUpperAffineEval] using hg0
    simp only [if_true,actualGaussScalar,hzero]
    rw [originalUpperCoefficientPullback_phase,hx,hpoint,ht,hs]
  · have hr₁ : 1≤r := by omega
    rw [originalUpperCoefficientPullback_normal F g r hr₁,
      hx,ht,hs,if_neg hr',sub_zero]
    rfl

/-- Covariance also holds after any fixed local polynomial seed that vanishes
at the selected native endpoint. -/
theorem actual_gauss_scalar_germ_in_fixed_seed {k n : ℕ} (hn : 1≤n)
    (F : CoefficientSpace k) (V : Set OriginalGaussPlane) (hV : IsOpen V)
    (b : OriginalGaussPlane→OriginalGaussPlane) (hb : ContinuousOn b V)
    (hReg : ∀ a∈V, b a∈originalGaussRegularRootSet F n (a 0) (a 1))
    (a : OriginalGaussPlane) (ha : a∈V)
    (hκ : gaussRootNormalPivot F n a (b a)≠0) (hr : gaussRootFirstCurvature F n a (b a)≠0)
    (ψ : Tangent→Tangent) (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0=0) :
    let g := originalGaussLiftFrame (n:=n) F a (b a)
    let J := stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)
    J∈physicalGaussSlice k n →
    ∀ r : ℕ,
      (fun t => gaussScalarInSeed r (selectedPhysicalGraph k n) (selectedGaussInverse k n) ψ (J,t))
      =ᶠ[𝓝 (0:Tangent)] fun t =>
        actualGaussScalar F b r (a+ψ t) - if r=0 then actualGaussScalar F b 0 a else 0 := by
  intro g J hJ r
  have h := actual_gauss_scalar_germ_in_normalized_lift hn F V hV b hb hReg a ha hκ hr hJ r
  have ht : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,hψ0] using hψ
  filter_upwards [ht.eventually h] with t he
  change gaussScalarInSeed r (selectedPhysicalGraph k n) (selectedGaussInverse k n) id (J,ψ t)=_
  exact he

end PaperI.GaussWidths
