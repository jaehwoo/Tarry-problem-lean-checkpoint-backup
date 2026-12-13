import PaperILean.Nov17GaussWindowPivots
import PaperILean.GaussAtlasExplicitWindow
import PaperILean.GaussAtlasStoppedComparison

/-! The coefficient-only near-model window bounds the original pivots before
any centerline seed is chosen. The normalized-origin formulas refer to the
same selected physical root and original lift. -/

noncomputable section
namespace PaperI.GaussWidths
open Set Filter Metric GaussAtlas StrongAtlasActualConstantColumn
open scoped Topology ContDiff

theorem actual_gauss_lift_raw_pivots {k n : ℕ} (hn : 1≤n)
    (F : CoefficientSpace k) (a w : OriginalGaussPlane)
    (hReg : w∈originalGaussRegularRootSet F n (a 0) (a 1))
    (hκ : gaussRootNormalPivot F n a w≠0)
    (hr : gaussRootFirstCurvature F n a w≠0) :
    let g := originalGaussLiftFrame (n:=n) F a w
    let J := stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)
    normalPivotLinear k n J=gaussRootNormalPivot F n a w ∧
      gaussRootFirstCurvature F n a w = -gaussNumeratorLinear k n J / normalPivotLinear k n J := by
  intro g J
  obtain ⟨_,c,hc0,hc,hroot,hcy,hrEq⟩ := originalGauss_rational_actual_regular_root F a w
    (originalGaussParameterEquations_zero F n a w hReg) hκ hr
  let Y : OriginalGaussPlane → ℝ := fun _ => w 1
  let v : OriginalGaussPlane := ![Y a,a 1]
  have hc₂ := hc.of_le (by decide : (2:WithTop ℕ∞)≤∞)
  have hκc : originalNormalPhase F (n+1) (originalNormalLift c v)≠0 := by
    simpa only [originalNormalLift,v,Y,hc0,gaussRootNormalPivot,gaussRootPhysicalPoint] using hκ
  have hgc : g=originalGaussFrameField c Y a := by
    have h := originalGaussLiftFrame_eq F c Y a hc₂ hroot hκc
    have hb : (![c v,Y a] : OriginalGaussPlane)=w := by
      ext i; fin_cases i
      · exact hc0
      · rfl
    rwa [show c ![Y a,a 1]=c v from rfl,hb] at h
  let b := originalGaussGraphPullback g c
  have hbase : originalGaussGraphBaseChange g 0=v := by
    rw [hgc]
    exact originalGaussFrameField_base_zero c Y a
  have hb : ContDiffAt ℝ 2 b 0 := originalGaussGraphPullback_contDiffAt g c 0 2 (hbase.symm ▸ hc₂)
  have hb0 : b 0=0 := by
    change originalGaussGraphPullback g c 0=0
    rw [hgc]
    exact originalGaussFrameField_pullback_value_zero c Y a
  have hbRoot : ∀ᶠ q in 𝓝 (0:OriginalGaussPlane), normalValue k J n (originalNormalLift b q)=0 := by
    have h := originalGaussFrameField_normal_root_germ F c Y a n hn hroot
    filter_upwards [h] with q hq
    rw [stoppedAtlasCoefficients_normal]
    simpa only [← hgc] using hq
  have hP : normalPivotLinear k n J=gaussRootNormalPivot F n a w := by
    change normalValue k (stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)) (n+1) 0=_
    rw [stoppedAtlasCoefficients_normal,hgc,originalGaussFrameField_normal_at_origin F c Y a (n+1) (by omega)]
    simp only [originalNormalLift,v,Y,hc0,gaussRootNormalPivot,gaussRootPhysicalPoint]
    rfl
  have hP' : fderiv ℝ (normalValue k J n) 0 ![1,0,0]=normalPivotLinear k n J := by
    change fderiv ℝ (normalValue k (stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)) n) 0 ![1,0,0]=_
    rw [show normalValue k (stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)) n=
      originalNormalPhase (originalUpperCoefficientPullback F g) n from funext (stoppedAtlasCoefficients_normal _ _)]
    rw [originalNormalPhase_dx]
    change originalNormalPhase (originalUpperCoefficientPullback F g) (n+1) 0=normalValue k J (n+1) 0
    exact (stoppedAtlasCoefficients_normal _ _ _).symm
  have hbY : originalGaussCy b 0=0 := by
    rw [show b=originalGaussGraphPullback g c from rfl,
      originalGaussGraphPullback_Cy c g 0 (hbase.symm ▸ hc₂.differentiableAt (by norm_num)),hbase,hcy,hgc]
    change a 0-a 0=0
    ring
  have hbR : originalGaussR b 0=gaussRootFirstCurvature F n a w := by
    rw [show b=originalGaussGraphPullback g c from rfl,
      originalGaussGraphPullback_R c g 0 (hbase.symm ▸ hc₂),hbase]
    exact hrEq
  have hx : originalNormalLift b 0=0 := by
    ext i; fin_cases i <;> simp [originalNormalLift,hb0]
  have hV : originalNormalLiftLinear b 0 (![1,0] : OriginalGaussPlane)=fullPhysicalY := by
    rw [originalNormalLiftLinear_apply]
    have hbY' : fderiv ℝ b 0 (![1,0] : OriginalGaussPlane)=0 := hbY
    rw [hbY']
    ext i; fin_cases i <;> rfl
  have hh := originalNormal_root_second_identity (normalValue k J n) b 0
    (![1,0] : OriginalGaussPlane) ![1,0] (normalValue_contDiff _ _ _ _).contDiffAt hb hbRoot
  rw [hx,hV,hP',← gaussNumeratorLinear_apply] at hh
  rw [← originalGauss_partial_fderiv b 0 _ _ hb] at hh
  change gaussNumeratorLinear k n J+originalGaussR b 0*normalPivotLinear k n J=0 at hh
  refine ⟨hP,?_⟩
  rw [← hbR]
  apply (eq_div_iff (hP.symm ▸ hκ)).2
  linarith only [hh]

theorem actual_gauss_lift_inverse_pivots_near_model {k n : ℕ} (hn : 1≤n)
    (F : CoefficientSpace k) (a w : OriginalGaussPlane)
    (hReg : w∈originalGaussRegularRootSet F n (a 0) (a 1))
    (hκ : gaussRootNormalPivot F n a w≠0) (hr : gaussRootFirstCurvature F n a w≠0)
    (H : ℝ) (hH : 1≤H) (F₀ : FullCoefficients k)
    (hF₀ : ‖F₀‖≤H) (hN : H⁻¹≤|normalPivotLinear k n F₀|)
    (hν : (H^2)⁻¹≤|gaussNumeratorLinear k n F₀|) :
    let g := originalGaussLiftFrame (n:=n) F a w
    let J := stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)
    J∈physicalGaussSlice k n →
    ‖J-F₀‖≤pivotComparisonRadius k n H →
    |(gaussRootNormalPivot F n a w)⁻¹|≤completeComparisonSize k n H ∧
      |(gaussRootFirstCurvature F n a w)⁻¹|≤completeComparisonSize k n H := by
  intro g J hJ hNear
  obtain ⟨hP,hR⟩ := actual_gauss_lift_raw_pivots hn F a w hReg hκ hr
  let d : GaussData (2*k) := 0
  have hd : d∈centeredData k H := by
    apply (centeredData_mem d).2
    refine ⟨by simpa [d] using zero_le_one.trans hH,?_⟩
    ext j
    simp [d,fixedGaussSeed,readGaussSeed_eq]
  have hm : (J,d)∈completeComparisonWindow k n F₀ H := by
    exact ⟨⟨by simpa only [mem_closedBall,dist_eq_norm] using hNear,hJ⟩,hd⟩
  have hh := completeComparisonWindow_conditioned H hH F₀ hF₀ hN hν
  have hp := hh.normalInverse (J,d) hm
  rw [← normalPivotLinear_apply,hP] at hp
  have hc := hh.curvatureInverse (J,d) hm
  have hraw := (graph_curvature_eq_raw J (selectedPhysicalGraph k n) hJ
    ((hh.graphSmooth (J,d) hm).of_le (by exact_mod_cast (by omega : 2 ≤ 2*k+3)))
    (hh.graphCenter (J,d) hm) (hh.graphRoot (J,d) hm) (hP.symm ▸ hκ)).2
  change |(fderiv ℝ (graphDy (selectedPhysicalGraph k n) J) 0 yDirection)⁻¹|≤_ at hc
  rw [hraw,← hR] at hc
  exact ⟨hp,hc⟩

private theorem diagonal_model_raw_pivots {k n : ℕ} (hn : 1≤n)
    (F₀ : FullCoefficients k) (f : Polynomial ℝ) (r d l lz : ℝ)
    (hF : ∀ x : ℝ, ∀ v : Tangent, normalValue k F₀ 0 ![x,v 0,v 1] =
      f.eval (x-physicalQuadratic r 0 d v)+l*v 0+lz*v 1+0)
    (h₀ : profileValue f 0 n=0) :
    normalPivotLinear k n F₀=profileValue f 0 (n+1) ∧
      gaussNumeratorLinear k n F₀= -(r*profileValue f 0 (n+1)) := by
  let Q := physicalQuadratic r 0 d
  have hp : normalPivotLinear k n F₀=profileValue f 0 (n+1) := by
    rw [normalPivotLinear_apply]
    change normalValue k F₀ (n+1) ![(0:ℝ),(0:Tangent) 0,(0:Tangent) 1] = _
    rw [quadraticProfile_normal F₀ f r 0 d l lz 0 hF]
    simp [profileValue,physicalQuadratic]
  have hF' : fderiv ℝ (normalValue k F₀ n) 0 ![1,0,0]=profileValue f 0 (n+1) := by
    have hLine : HasDerivAt (fun t => (![t,0,0] : Fin 3→ℝ)) ![1,0,0] 0 := by
      let L : ℝ→L[ℝ] (Fin 3→ℝ) := ContinuousLinearMap.pi ![1,0,0]
      have h (t : ℝ) : L t=![t,0,0] := by
        ext i; fin_cases i <;> simp [L]
      exact ((L.hasFDerivAt (x:=0)).hasDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall (fun t => (h t).symm))).congr_deriv (h 1)
    have hz : (![0,0,0] : Fin 3→ℝ)=0 := by ext i; fin_cases i <;> rfl
    have hdiff := ((normalValue_contDiff k F₀ n 1).differentiable (by simp)).differentiableAt
      (x:=0)
    have H := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hz.symm
    rw [← hp,normalPivotLinear_apply]
    exact H.deriv.symm.trans (normalValue_hasDerivAt_x k F₀ n 0 0).deriv
  have hQ : ContDiffAt ℝ 2 Q 0 := by
    change ContDiffAt ℝ 2 (physicalQuadratic r 0 d) 0
    unfold physicalQuadratic
    fun_prop
  have hq0 : Q 0=0 := by simp [Q,physicalQuadratic]
  have hroot : ∀ᶠ v in 𝓝 (0:Tangent), normalValue k F₀ n (originalNormalLift Q v)=0 := by
    refine Eventually.of_forall (fun v => ?_)
    change normalValue k F₀ n ![Q v,v 0,v 1]=0
    rw [quadraticProfile_normal F₀ f r 0 d l lz 0 hF]
    simpa [Q,profileValue,show n≠0 by omega] using h₀
  have hqy : fderiv ℝ Q 0 yDirection=0 := by rw [physicalQuadratic_dy]; simp
  have hP : originalNormalLiftLinear Q 0 yDirection=fullPhysicalY := by
    rw [originalNormalLiftLinear_apply,hqy]
    ext i; fin_cases i <;> rfl
  have hQ0 : originalNormalLift Q 0=0 := by
    ext i; fin_cases i <;> simp [originalNormalLift,hq0]
  have hD : fderiv ℝ (fun v => fderiv ℝ Q v yDirection) 0 yDirection=r := by
    have hf : (fun v => fderiv ℝ Q v yDirection)=fun v : Tangent => r*(v 0)+0*(v 1) :=
      funext (physicalQuadratic_dy r 0 d)
    rw [hf,physicalQuadratic_dyy]
  have h := originalNormal_root_second_identity (normalValue k F₀ n) Q 0 yDirection yDirection
    (normalValue_contDiff _ _ _ _).contDiffAt hQ hroot
  rw [hQ0,hP,hF',← gaussNumeratorLinear_apply,← originalGauss_partial_fderiv _ _ _ _ hQ,hD] at h
  exact ⟨hp,by linarith only [h]⟩

/-- Read the same stopped-model witness at the original selected point.
The numerical envelope requirements are exactly the model conditioning
and small complete defect from the atlas. -/
theorem stopped_gauss_outer_inverse_pivots {k n : ℕ} (hn : 1≤n)
    (F : CoefficientSpace k) (x : PhysicalSpace) (B : PositiveFrame) (shape : Fin 3→ℝ)
    (s : OriginalGaussWindowBounds)
    (bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ)
    (p : GaussCutPhaseParam k→ℝ) (a w : OriginalGaussPlane)
    (hReg : w∈originalGaussRegularRootSet F n (a 0) (a 1))
    (hOuter : gaussOriginalOuter F n x B shape s (gaussModelsAt (gaussStoppedQuadraticFamily k n bounds) p) a w)
    (hκ : 0≤s.normalOut) (hr : 0≤s.curvatureOut)
    (H : ℝ) (hH : 1≤H)
    (hN : MvPolynomial.eval p (bounds 0)≤H)
    (hP : H⁻¹≤MvPolynomial.eval p (bounds 3)) (hR : H⁻¹≤MvPolynomial.eval p (bounds 4))
    (hE : s.defectOut≤pivotComparisonRadius k n H) :
    let g := originalGaussLiftFrame (n:=n) F a w
    let J := stoppedAtlasCoefficients k (originalUpperCoefficientPullback F g)
    J∈physicalGaussSlice k n →
    gaussRootNormalPivot F n a w≠0 ∧ gaussRootFirstCurvature F n a w≠0 ∧
    |(gaussRootNormalPivot F n a w)⁻¹|≤completeComparisonSize k n H ∧
    |(gaussRootFirstCurvature F n a w)⁻¹|≤completeComparisonSize k n H := by
  intro g J hJ
  obtain ⟨M,hM,hNear,hTests⟩ := gaussStoppedOuter_atlasDefect F x B shape s bounds p a w hOuter
  obtain ⟨v,_,_,_,_,hF₀,_,hExact,h₀,hκL,_,hrL,_,_⟩ := gaussStoppedModel_atlasInput hn bounds p M hM
  let F₀ := stoppedAtlasCoefficients k M
  have hκ' : gaussRootNormalPivot F n a w≠0 := abs_pos.mp (hκ.trans_lt hTests.normal.1)
  have hr' : gaussRootFirstCurvature F n a w≠0 := abs_pos.mp (hr.trans_lt hTests.curvature.1)
  have hMκ : H⁻¹≤|normalPivotLinear k n F₀| := by
    rw [(diagonal_model_raw_pivots hn _ _ _ _ _ _ hExact h₀).1]
    exact hP.trans hκL
  have hMν : (H^2)⁻¹≤|gaussNumeratorLinear k n F₀| := by
    rw [(diagonal_model_raw_pivots hn _ _ _ _ _ _ hExact h₀).2,abs_neg,abs_mul,← inv_pow,pow_two]
    exact mul_le_mul (hR.trans hrL) (hP.trans hκL)
      (inv_nonneg.mpr (zero_le_one.trans hH)) (abs_nonneg _)
  exact ⟨hκ',hr',actual_gauss_lift_inverse_pivots_near_model hn F a w hReg hκ' hr' H hH F₀
    (hF₀.trans hN) hMκ hMν hJ (hNear.le.trans hE)⟩

end PaperI.GaussWidths
