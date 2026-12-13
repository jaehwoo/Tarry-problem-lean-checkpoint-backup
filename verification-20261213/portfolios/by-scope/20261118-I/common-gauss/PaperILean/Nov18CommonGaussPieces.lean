import PaperILean.Nov17GaussVolumeOriginal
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
/-- Fixed original anchor and scale. Each phase can choose its own actual piece and strip.
The common endpoint and term catalogue are used before the coefficient volume integral. -/
theorem original_all_piece_gauss_coefficient_volume_fixed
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
    ∀ (Phase : Set (CoefficientSpace k)) (anchor : Fin 6→ℝ)
      (Uwin : GaussFixedPhaseWindow k P winSize winDegree winPow),
      (∀ F∈Phase, ∃ G : GaussAssignedVolumeGeometry k m P L W q e bounds Bphys shape s Tcut schema,
        F∈G.phases ∧ G.anchor=anchor ∧ G.phases⊆Phase) →
      (∀ F∈Phase, StoppedGaussModelBounds bounds
        (gaussCutPhaseParams F 0 Bphys s shape 0 0 0 Tcut) (P^b)) →
      (∀ F∈Phase, originalUpperCoefficientPullback F anchor∈Uwin.phases) →
      volume ((fun F => originalUpperCoefficientPullback F anchor) '' Phase) ≤
        ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaGrid k))) +
        ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaWeighted k m))) := by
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
  intro P L W hP hW hWL bounds Bphys shape s Tcut hDef hnOut hrOut Phase anchor Uwin hGeometry hBounds hWindow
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
  let anchored (F : CoefficientSpace k) := originalUpperCoefficientPullback F anchor
  let En := anchored '' Phase
  let a₀ := ENNReal.ofReal (L*W/(2*Q))
  have ha₀ : a₀≠0 := (ENNReal.ofReal_pos.mpr (by dsimp [Q]; positivity)).ne'
  have ha₀Top : a₀≠∞ := ENNReal.ofReal_ne_top
  let candidate := gaussIncidenceCandidate ((2*P^e+2)*L)
  let hkI : m+1≤k := by omega
  let rI := rowIndex .gauss hm hkI
  let use (w : Bool) : Set (PhysicalCoordinates k) := {x | ∃ (rel : Fin 6→ℝ)
      (tag : NativeTag (chartCatalogue k (by omega) w Q L W c B ε)),
      x.2=![rel 0,rel 5] ∧ (∀ i, originalUpperCoefficientPullback x.1 rel (rI i)=0) ∧
      x.2∈candidate ∧ x.1∈Uwin.phases ∧
      (splitCoefficients rI (originalUpperCoefficientPullback x.1 rel)).1∈
        gaussFixedTagDomain hm hkI hmk w tag.val tag.reference Width ρ Vnorm L W}
  let good := use false ∪ use true
  by_cases hLarge : P^cut<L
  · have hGood : ∀ F∈En, a₀≤(volume : Measure Center) {v | (F,v)∈good} := by
      rintro _ ⟨F₀,hF₀,rfl⟩
      obtain ⟨G,hFmem,hAnchor,hSubPhase⟩ := hGeometry F₀ hF₀
      obtain ⟨patch⟩ := hPrepare' P L W hP hW hWL bounds Bphys shape s Tcut hDef hnOut hrOut G
        (fun f hf => hBounds f (hSubPhase hf))
      let f : G.phases := ⟨F₀,hFmem⟩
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
      let V (F : G.phases) := {x | nativeGaussStripCoordinates (dir F) (Γ F) x ∈ U F}
      let amp := 2*Cp*(2*Q)^(2*k+1)
      let Bsc := amp*(CommonNullAssignment.nullOriginalNormalBudget k*Vnorm)
      let Msc := amp*(2*(Vnorm*Kinv))
      have hSub (F : G.phases) (u : U F) : z F u∈G.strip.strip F G.width :=
        G.physicalPoint_mem_closed F u (patch.Uopen F u.property)
      let v (F : G.phases) (u : U F) := relativeGaussPoint anchor (z F u)
      have hVArea : a₀≤volume (V f) := patch.area f
      refine hVArea.trans ((relativeGaussPoint_image_volume anchor (V f)).symm.le.trans ?_)
      apply measure_mono
      rintro _ ⟨y,hy,rfl⟩
      let u : U f := ⟨nativeGaussStripCoordinates (dir f) (Γ f) y,hy⟩
      have he : z f u=y := by
        apply nativeGaussStripCoordinates_injective (dir f) (Γ f)
        exact G.physicalPoint_readout f u
      rw [← he]
      let S₁ := S f u
      let rel := originalUpperAffineComp (originalUpperAffineInv anchor) (g f u)
      have hRel : originalUpperCoefficientPullback (anchored f.val) rel=J f u :=
        relativeGauss_frame_pullback f.val anchor (g f u)
      have hv : v f u=![rel 0,rel 5] := by
        change relativeGaussPoint anchor (z f u)=_
        have hz : z f u=originalGaussProjection (g f u) :=
          gauss_fixed_normalized_point (n:=m-1) f.val (pt f u) (G.root f (pt f u))
        rw [hz]
        exact relativeGaussPoint_apply anchor (g f u)
      have hcand : v f u∈candidate := relativeGaussPoint_mem_candidate anchor ((hAnchor ▸ G.candidate f f.property))
        (G.regionContains f f.property (hSub f u))
      have hComp := (M f u).complete_comparison hk hm hmk hH
      have hHle := gauss_chart_reference_le_comparison k (m-1) hH
      have hG' := hGraph (completeComparisonSize k (m-1) H) _ hComp S₁.w (gaussOrder k m hmk)
        (by dsimp [gaussOrder]; omega) (by dsimp [gaussOrder]; omega)
        (coefficientsInDegree k (J f u)) S₁.data S₁.reference S₁.window
        (S₁.reference_norm.trans hHle) (S₁.reference_inverse_norm.trans hHle)
      have hGC : D*(completeComparisonSize k (m-1) H)^sGraph≤Width := by
        dsimp only [Width]
        apply le_trans _ (pow_le_pow_right₀ hP1 (le_max_left _ _))
        rw [pow_add P d, pow_mul P r]
        exact mul_le_mul (hDpow P hP) (pow_le_pow_left₀ (by have := hComp.Hbound; positivity) (hR) _)
          (by have := hComp.Hbound; positivity) (by positivity)
      have hRound' := patch.rounded f u hLarge
      obtain ⟨a,ha,y,hy,hyEq,hyErr⟩ := hRound'
      have hU := patch.Uopen f u.property
      have hs : u.val.2∈Icc (G.strip.left f) (G.strip.right f) := Ioo_subset_Icc_self hU.2
      have hΓ : ContDiffAt ℝ (2*k : ℕ) (Γ f) u.val.2 :=
        ((G.prepared f f.property).2.1 u.val.2 hs).contDiffAt
      have hScalar := actual_rounded_gauss_scalar_widths (by omega : 1≤k) hm f.val (chart f) (G.openChart_open f f.property)
        (G.root f) ((G.chartContinuous f f.property).mono (G.openChart_subset f f.property)) (G.openChart_regular f f.property) (dir f) (Γ f) u.val hΓ (pt f u) rfl
        ⟨u.val,hU,rfl⟩ (patch.normal_ne f u) (patch.curvature_ne f u) L W c Bsc Msc hW0 hWL hL1 hc0
        (by have := CommonNullAssignment.nullOriginalNormalBudget_pos k; dsimp [Bsc,amp,Q,Vnorm]; positivity)
        (by dsimp [Msc,amp,Q,Vnorm,Kinv]; positivity)
        (patch.positiveWidths f u) (fun j hj hjN => patch.parentPure f u j hj (hjN.trans (Nat.le_succ _)))
        (fun i j hi hij => patch.parentMixed f u i j hi (hij.trans (Nat.le_succ _)))
        (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) a)
        (roundedBoxPoint (fun _ => ε) y) (fun j => (hyErr j).le) (patch.regular f u).1
      have hScalar' : ∀ r≤k, ∀ i j, i+j≤2*k →
        GaussScalarWidthAt r i j Width L W (spatialTaylorCoeff i j (fun t =>
          gaussScalarInSeed r (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
            (fixedGaussSeed k (2*k) S₁.data) (stoppedAtlasCoefficients k (J f u),t))) := by
        intro r hrK i j hij
        rw [show S₁.data=_ from hyEq]
        apply gauss_row_width_mono hL0.le hW0.le _ (hScalar r hrK i j hij)
        exact (hSC P c hP hc0 hc1).trans (pow_le_pow_right₀ hP1 (le_max_right _ _))
      obtain ⟨tag,hTag⟩ := S₁.long_mem_native_tag hk hm hL0 hW0 (J f u) Vnorm Width (patch.regular f u)
        (patch.rows f u) (patch.norm_bound f u) (patch.rounded f u hLarge) (fun i _ => (hG' i).trans hGC) hScalar'
      have hTagUse : (anchored f.val, v f u)∈use S₁.w := by
        refine ⟨rel,tag,hv,?_,hcand,hWindow F₀ hF₀,?_⟩
        · rw [hRel]; exact patch.rows f u
        · rw [hRel]; exact hTag
      cases hw : S₁.w with
      | false => exact Or.inl (hw ▸ hTagUse)
      | true => exact Or.inr (hw ▸ hTagUse)
    have hCap := hHaar hP Uwin.atoms Uwin.phases Uwin.size Uwin.degree Uwin.format Uwin.norm Uwin.pivot
    obtain ⟨Eg,Ew,hEq,_,_,hEg,hEw⟩ := hLongVolume (Q:=Q) (Bref:=B) hP
      (pow_nonneg hP0.le q) (pow_nonneg hP0.le (2*b+1)) (pow_le_pow_right₀ hP1 (le_max_left q h))
      (hBP.trans (pow_le_pow_right₀ hP1 (le_max_right q h))) hW hWL En good use a₀ ha₀ ha₀Top hGood candidate
      (gaussIncidenceCandidate_measurable _) (gauss_candidate_ratio e q hP hW hWL) Uwin.phases Uwin.measurable hCap (by
        intro x hx
        have hx' : ∃ w, x∈use w := hx.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
        obtain ⟨w,hh⟩ := hx'
        obtain ⟨rel,tag,hp,hr,hc,hw,ht⟩ := hh
        exact ⟨rel,w,tag,⟨rel,tag,hp,hr,hc,hw,ht⟩,hp,hr,hc,hw,ht⟩)
    calc
      volume (anchored '' Phase) = volume (Eg∪Ew) := congrArg volume hEq.symm
      _ ≤ volume Eg+volume Ew := measure_union_le _ _
      _ ≤ _ := add_le_add (hEg.trans (gauss_power_loss_mono hP hL0 hW0 (le_max_right _ _) _ _))
        (hEw.trans (gauss_power_loss_mono hP hL0 hW0 (le_max_right _ _) _ _))
  · have hEn : En⊆Uwin.phases := by rintro _ ⟨F,hF,rfl⟩; exact hWindow F hF
    obtain ⟨hg,_⟩ := hShort m hP hW hWL (le_of_not_gt hLarge) anchor Uwin.phases En En En
      hEn (subset_refl _) (subset_refl _) Uwin.norm
    rw [WideRibbon.original_upper_pullback_volume] at hg
    exact (hg.trans (gauss_power_loss_mono hP hL0 hW0 (le_max_left _ _) _ _)).trans le_self_add

end PaperI.GaussVolume
