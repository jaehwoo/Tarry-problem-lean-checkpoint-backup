import PaperILean.Nov17GaussVolumePreparation
import PaperILean.GaussExponentMargins

/-! I2745–2765 for the actual original Gauss strip, in the complete
coefficient coordinates of its original fixed anchor. -/

noncomputable section
namespace PaperI.GaussVolume

open Set Filter MeasureTheory GaussAtlas GaussWidths StrongAtlas StrongAtlasActualConstantColumn
open OrderMSlice OrderMIncidence OriginalHaarWindowMeasures CollarNet Preparation
open GaussScaleConversion NormalFiltrationComplete
open WideRibbon (Plane)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open ParentLift (coefficientsInDegree)
open scoped ENNReal Topology

private theorem gauss_power_loss_mono {P L W : ℝ} {p q : ℕ} (hP : 2≤P)
    (hL : 0<L) (hW : 0<W) (hpq : p≤q) (x y : ℝ) :
    ENNReal.ofReal (P^p*((L*W)^x*(L/W)^y))≤ENNReal.ofReal (P^q*((L*W)^x*(L/W)^y)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) hpq) (by positivity))

private theorem gauss_chart_reference_le_comparison (k n : ℕ) {H : ℝ} (hH : 1≤H) :
    H≤completeComparisonSize k n H := by
  unfold completeComparisonSize
  have h := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤4) (pivotOperatorSize_ge_one k n)
  calc
    H = 1*H^1 := by simp
    _ ≤ 4*pivotOperatorSize k n*H^3 :=
      mul_le_mul h (pow_le_pow_right₀ hH (by decide : 1≤3)) (by positivity) (by linarith)

private theorem gauss_row_width_mono {r i j : ℕ} {B B' L W v : ℝ}
    (hL : 0≤L) (hW : 0≤W) (hB : B≤B') (h : GaussScalarWidthAt r i j B L W v) :
    GaussScalarWidthAt r i j B' L W v := by
  apply h.trans
  apply mul_le_mul_of_nonneg_right hB
  split <;> rename_i hr
  · split
    · exact hL
    · exact hW
  · norm_num

/-- First choose the inverse-polynomial model defect, then the strip loses
powers from its own fixed preparation and packing. No derivative estimates,
output-box claims, per-tag masses, fiber estimates, or chart coverage
are retained as premises. -/
theorem published_original_gauss_coefficient_volume_fixed
    (k m b : ℕ) (hk : 6≤k) (hm : 2≤m) (hmk : m≤k/2)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ E : ℕ, 0<E ∧
    ∀ (q e winSize winDegree winPow : ℕ) (schema : GaussCenterlineSchema),
    ∃ C : ℕ, ∀ (P L W : ℝ), 2≤P → 1≤W → W≤L →
    ∀ (bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ)
      (Bphys : PositiveFrame) (shape : Fin 3→ℝ) (s : OriginalGaussWindowBounds) (Tcut : ℝ),
      s.defectOut≤(P^E)⁻¹ → 0≤s.normalOut → 0≤s.curvatureOut →
    ∀ (G : GaussAssignedVolumeGeometry k m P L W q e bounds Bphys shape s Tcut schema)
      (Uwin : GaussFixedPhaseWindow k P winSize winDegree winPow),
      (∀ F∈G.phases, StoppedGaussModelBounds bounds
        (gaussCutPhaseParams F 0 Bphys s shape 0 0 0 Tcut) (P^b)) →
      (∀ F∈G.phases, originalUpperCoefficientPullback F G.anchor∈Uwin.phases) →
      ∃ Eg Ew : Set (CoefficientSpace k),
        Eg∪Ew=(fun F => originalUpperCoefficientPullback F G.anchor) '' G.phases ∧
        (∀ F∈Eg, G.UsesChart hmk false F) ∧ (∀ F∈Ew, G.UsesChart hmk true F) ∧
        volume Eg≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaGrid k))) ∧
        volume Ew≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaWeighted k m))) ∧
        0<gammaGrid k ∧ 0<gammaWeighted k m ∧ beta k 2≤beta k m ∧
        GaussExponentMargins.chiR k+2<beta k m ∧ (10≤k → GaussExponentMargins.chiR k+4<beta k m) := by
  classical
  obtain ⟨h,E,A,r,hE,hA,hSizes,hPrepare⟩ := published_gauss_selected_patch k m b hk hm hmk hDD hCell hHardt hQE
  obtain ⟨D,hD,sGraph,hGraph⟩ := actualGauss_restored_uniform_row_bound k m
  obtain ⟨d,hDpow⟩ := uniform_constant_le_power D
  refine ⟨E,hE,?_⟩
  intro q e winSize winDegree winPow schema
  obtain ⟨Cp,hCp,hPrepare'⟩ := hPrepare q e schema
  obtain ⟨sc,hSC⟩ := gauss_scalar_output_envelope k q (b+1) r Cp (zero_le_one.trans hCp)
  let Box := max (d+r*sGraph) sc
  let cut := A+q+1
  obtain ⟨hHaarPow,hHaar⟩ := gauss_haar_window_uniform k winSize winDegree winPow hCell hPath hHardt hQE hNash hPiece
  obtain ⟨Cshort,hShort⟩ := gauss_short_source_chart_caps k cut winPow
  obtain ⟨Clong,hLongVolume⟩ := gauss_volume_with_native_chart_membership hk hm hmk hCell
    hHardt.toHardtTriviality hQuant (max q h) A (b+1) Box E hHaarPow (2*e+q+7)
  let C := max Cshort Clong
  refine ⟨C,?_⟩
  intro P L W hP hW hWL bounds Bphys shape s Tcut hDef hnOut hrOut G Uwin hBounds hWindow
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hL1 : 1≤L := hW.trans hWL
  have hW0 : 0<W := zero_lt_one.trans_le hW
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  let H := P^h
  let B := P^(2*b+1)
  let Q := P^q
  let Vnorm := P^(b+1)
  let Kinv := P^r
  let Width := P^Box
  let ρ := (P^E)⁻¹
  let ε := (P^A)⁻¹
  let c := ε/2
  have hc0 : 0≤c := by dsimp [c,ε]; positivity
  have hc1 : c≤1 := by
    dsimp [c,ε]
    have h := inv_le_one_of_one_le₀ (one_le_pow₀ hP1 (n:=A))
    linarith
  obtain ⟨hH,hBP,hR⟩ := hSizes P hP
  obtain ⟨patch⟩ := hPrepare' P L W hP hW hWL bounds Bphys shape s Tcut hDef hnOut hrOut G hBounds
  let Phase := G.phases
  let anchored (F : CoefficientSpace k) := originalUpperCoefficientPullback F G.anchor
  let En := anchored '' Phase
  let Γ := G.centerlineFun
  let dir := G.stripDir
  let chart := G.openChart
  let pt := G.nativePoint
  let z := G.physicalPoint
  let g := G.liftAt
  let J := G.normalizedAt
  let U := patch.U
  let M := patch.model
  let S := patch.selected
  let V (F : Phase) := {x | nativeGaussStripCoordinates (dir F) (Γ F) x ∈ U F}
  let a₀ := ENNReal.ofReal (L*W/(2*Q))
  have ha₀ : a₀≠0 := (ENNReal.ofReal_pos.mpr (by dsimp [Q]; positivity)).ne'
  have ha₀Top : a₀≠∞ := ENNReal.ofReal_ne_top
  let amp := 2*Cp*(2*Q)^(2*k+1)
  let Bsc := amp*(CommonNullAssignment.nullOriginalNormalBudget k*Vnorm)
  let Msc := amp*(2*(Vnorm*Kinv))
  have hSub (F : Phase) (u : U F) : z F u∈G.strip.strip F G.width :=
    G.physicalPoint_mem_closed F u (patch.Uopen F u.property)
  let v (F : Phase) (u : U F) := relativeGaussPoint G.anchor (z F u)
  let good : Set (PhysicalCoordinates k) := {x | ∃ (F : Phase) (u : U F), x=(anchored F,v F u)}
  let use (w : Bool) : Set (PhysicalCoordinates k) :=
    {x | ∃ (F : Phase) (u : U F), x=(anchored F,v F u) ∧ (S F u).w=w}
  have hUse (w : Bool) (F : CoefficientSpace k) (hF : ∃ v,(F,v)∈use w) : G.UsesChart hmk w F := by
    obtain ⟨_,f,u,he,hw⟩ := hF
    have hAnch : F=anchored f := congrArg Prod.fst he
    have hZ : (WithLp.equiv 2 (Fin 2→ℝ)) (z f u)=pt f u := (WithLp.equiv 2 _).apply_symm_apply _
    refine ⟨f.val,f.property,hAnch,z f u,hSub f u,?_⟩
    simp only [hZ]
    exact ⟨patch.regular f u,H,B,c,ε,ρ,(M f u).F₀,inv_pos.mpr (pow_pos hP0 _),S f u,hw⟩
  have hMargins := GaussExponentMargins.gauss_exponent_margins_stage.2.2.2 k m hk hm (by omega)
  have hNum : 0<gammaGrid k ∧ 0<gammaWeighted k m ∧ beta k 2≤beta k m ∧
      GaussExponentMargins.chiR k+2<beta k m ∧ (10≤k → GaussExponentMargins.chiR k+4<beta k m) :=
    ⟨hMargins.2.2.2.2.1,hMargins.2.2.2.2.2,hMargins.1,hMargins.2.1,fun h => (hMargins.2.2.1 h).2.2⟩
  have hGood : ∀ F∈En, a₀≤(volume : Measure Center) {v | (F,v)∈good} := by
    rintro _ ⟨F,hF,rfl⟩
    let F' : Phase := ⟨F,hF⟩
    have hVArea : a₀≤volume (V F') := patch.area F'
    refine hVArea.trans ((relativeGaussPoint_image_volume G.anchor (V F')).symm.le.trans ?_)
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩
    let u := nativeGaussStripCoordinates (dir F') (Γ F') x
    have hu : u∈U F' := hx
    have he : z F' u=x := by
      apply nativeGaussStripCoordinates_injective (dir F') (Γ F')
      exact G.physicalPoint_readout F' u
    exact ⟨F',⟨u,hu⟩,congrArg (fun z => (anchored F,relativeGaussPoint G.anchor z)) he.symm⟩
  by_cases hLarge : P^cut<L
  · let candidate := gaussIncidenceCandidate ((2*P^e+2)*L)
    have hCap := hHaar hP Uwin.atoms Uwin.phases Uwin.size Uwin.degree Uwin.format Uwin.norm Uwin.pivot
    let hkI : m+1≤k := by omega
    let rI := rowIndex .gauss hm hkI
    have hCover : ∀ x∈good, ∃ (rel : Fin 6→ℝ) (w : Bool)
        (tag : NativeTag (chartCatalogue k (by omega) w Q L W c B ε)),
          x∈use w ∧ x.2=![rel 0,rel 5] ∧
          (∀ i, originalUpperCoefficientPullback x.1 rel (rI i)=0) ∧
          x.2∈candidate ∧ x.1∈Uwin.phases ∧
          (splitCoefficients rI (originalUpperCoefficientPullback x.1 rel)).1∈
            gaussFixedTagDomain hm hkI hmk w tag.val tag.reference Width ρ Vnorm L W := by
      rintro _ ⟨F,u,rfl⟩
      let S₁ := S F u
      let rel := originalUpperAffineComp (originalUpperAffineInv G.anchor) (g F u)
      have hRel : originalUpperCoefficientPullback (anchored F) rel=J F u :=
        relativeGauss_frame_pullback F.val G.anchor (g F u)
      have hv : v F u=![rel 0,rel 5] := by
        change relativeGaussPoint G.anchor (z F u)=_
        have hz : z F u=originalGaussProjection (g F u) :=
          gauss_fixed_normalized_point (n:=m-1) F.val (pt F u) (G.root F (pt F u))
        rw [hz]
        exact relativeGaussPoint_apply G.anchor (g F u)
      have hcand : v F u∈candidate := relativeGaussPoint_mem_candidate G.anchor (G.candidate F F.property)
        (G.regionContains F F.property (hSub F u))
      have hComp := (M F u).complete_comparison hk hm hmk hH
      have hHle := gauss_chart_reference_le_comparison k (m-1) hH
      have hG' := hGraph (completeComparisonSize k (m-1) H) _ hComp S₁.w (gaussOrder k m hmk)
        (by dsimp [gaussOrder]; omega) (by dsimp [gaussOrder]; omega)
        (coefficientsInDegree k (J F u)) S₁.data S₁.reference S₁.window
        (S₁.reference_norm.trans hHle) (S₁.reference_inverse_norm.trans hHle)
      have hGC : D*(completeComparisonSize k (m-1) H)^sGraph≤Width := by
        dsimp only [Width]
        apply le_trans _ (pow_le_pow_right₀ hP1 (le_max_left _ _))
        rw [pow_add P d, pow_mul P r]
        exact mul_le_mul (hDpow P hP) (pow_le_pow_left₀ (by have := hComp.Hbound; positivity) (hR) _)
          (by have := hComp.Hbound; positivity) (by positivity)
      have hRound' := patch.rounded F u hLarge
      obtain ⟨a,ha,y,hy,hyEq,hyErr⟩ := hRound'
      have hU := patch.Uopen F u.property
      have hs : u.val.2∈Icc (G.strip.left F) (G.strip.right F) := Ioo_subset_Icc_self hU.2
      have hΓ : ContDiffAt ℝ (2*k : ℕ) (Γ F) u.val.2 :=
        ((G.prepared F F.property).2.1 u.val.2 hs).contDiffAt
      have hScalar := actual_rounded_gauss_scalar_widths (by omega : 1≤k) hm F.val (chart F) (G.openChart_open F F.property)
        (G.root F) ((G.chartContinuous F F.property).mono (G.openChart_subset F F.property)) (G.openChart_regular F F.property) (dir F) (Γ F) u.val hΓ (pt F u) rfl
        ⟨u.val,hU,rfl⟩ (patch.normal_ne F u) (patch.curvature_ne F u) L W c Bsc Msc hW0 hWL hL1 hc0
        (by have := CommonNullAssignment.nullOriginalNormalBudget_pos k; dsimp [Bsc,amp,Q,Vnorm]; positivity)
        (by dsimp [Msc,amp,Q,Vnorm,Kinv]; positivity)
        (patch.positiveWidths F u) (fun j hj hjN => patch.parentPure F u j hj (hjN.trans (Nat.le_succ _)))
        (fun i j hi hij => patch.parentMixed F u i j hi (hij.trans (Nat.le_succ _)))
        (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) a)
        (roundedBoxPoint (fun _ => ε) y) (fun j => (hyErr j).le) (patch.regular F u).1
      have hScalar' : ∀ r≤k, ∀ i j, i+j≤2*k →
        GaussScalarWidthAt r i j Width L W (spatialTaylorCoeff i j (fun t =>
          gaussScalarInSeed r (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
            (fixedGaussSeed k (2*k) S₁.data) (stoppedAtlasCoefficients k (J F u),t))) := by
        intro r hrK i j hij
        rw [show S₁.data=_ from hyEq]
        apply gauss_row_width_mono hL0.le hW0.le _ (hScalar r hrK i j hij)
        exact (hSC P c hP hc0 hc1).trans (pow_le_pow_right₀ hP1 (le_max_right _ _))
      obtain ⟨tag,hTag⟩ := S₁.long_mem_native_tag hk hm hL0 hW0 (J F u) Vnorm Width (patch.regular F u)
        (patch.rows F u) (patch.norm_bound F u) (patch.rounded F u hLarge) (fun i _ => (hG' i).trans hGC) hScalar'
      refine ⟨rel,S₁.w,tag,⟨F,u,rfl,rfl⟩,hv,?_,hcand,hWindow F F.property,?_⟩
      · rw [hRel]
        exact patch.rows F u
      · rw [hRel]
        exact hTag
    obtain ⟨Eg,Ew,hEq,hEgUse,hEwUse,hEg,hEw⟩ := hLongVolume (Q:=Q) (Bref:=B) hP
      (pow_nonneg hP0.le q) (pow_nonneg hP0.le (2*b+1)) (pow_le_pow_right₀ hP1 (le_max_left q h))
      (hBP.trans (pow_le_pow_right₀ hP1 (le_max_right q h))) hW hWL En good use a₀ ha₀ ha₀Top hGood candidate
      (gaussIncidenceCandidate_measurable _) (gauss_candidate_ratio e q hP hW hWL) Uwin.phases Uwin.measurable hCap hCover
    exact ⟨Eg,Ew,hEq,(fun F hf => hUse false F (hEgUse F hf)),(fun F hf => hUse true F (hEwUse F hf)),
        hEg.trans (gauss_power_loss_mono hP hL0 hW0 (le_max_right _ _) _ _),
        hEw.trans (gauss_power_loss_mono hP hL0 hW0 (le_max_right _ _) _ _),hNum⟩
  · have hLsmall := le_of_not_gt hLarge
    let Eg := {F∈En | ∃ v, (F,v)∈use false}
    let Ew := {F∈En | ∃ v, (F,v)∈use true}
    have hEq : Eg∪Ew=En := by
      refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
      intro F hF
      have hp : (volume : Measure Center) {v | (F,v)∈good}≠0 :=
        ((pos_iff_ne_zero.mpr ha₀).trans_le (hGood F hF)).ne'
      obtain ⟨v,hv⟩ := nonempty_of_measure_ne_zero hp
      obtain ⟨f,u,he⟩ := hv
      cases hw : (S f u).w
      · exact Or.inl ⟨hF,⟨v,f,u,he,hw⟩⟩
      · exact Or.inr ⟨hF,⟨v,f,u,he,hw⟩⟩
    have hEn : En⊆Uwin.phases := by rintro _ ⟨F,hF,rfl⟩; exact hWindow F hF
    obtain ⟨hg,hw⟩ := hShort m hP hW hWL hLsmall G.anchor Uwin.phases En Eg Ew hEn
      inter_subset_left inter_subset_left Uwin.norm
    rw [WideRibbon.original_upper_pullback_volume] at hg hw
    exact ⟨Eg,Ew,hEq,(fun F hf => hUse false F hf.2),(fun F hf => hUse true F hf.2),
      hg.trans (gauss_power_loss_mono hP hL0 hW0 (le_max_left _ _) _ _),
      hw.trans (gauss_power_loss_mono hP hL0 hW0 (le_max_left _ _) _ _),hNum⟩

end PaperI.GaussVolume
