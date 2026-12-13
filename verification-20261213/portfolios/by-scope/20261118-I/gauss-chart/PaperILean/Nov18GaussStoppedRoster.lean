import PaperILean.Nov18CommonGaussStopped
noncomputable section
namespace PaperI.GaussVolume
open Set MeasureTheory GaussAtlas GaussScaleConversion SectionIntervalTransport FixedDRelativeStage
open scoped ENNReal
universe v

/-- The original stopped Gauss route in I2866. At fixed label and assigned scales,
all pieces and both rounded-chart catalogues are included in one volume bound. -/
theorem stopped_gauss_all_piece_area_and_geometry
    (k m b : ℕ) (hk : 10≤k) (hm : 2≤m) (hmk : m≤k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) :
    ∃ defect : ℕ, 0<defect ∧
    ∀ (B₀ e Epack winSize winDegree winPow : ℕ) (bounds : StoppedGaussBoundFamily k),
    ∃ C : ℕ, ∀ (ι : Type v) [Fintype ι] (B : PositiveFrame) (D d : Fin 3→ℝ)
      (s : OriginalGaussWindowBounds) (δ P Λ d₁ : ℝ)
      (point root : CoefficientSpace k→ι→OriginalGaussPlane)
      (active : CoefficientSpace k→ι→Prop) (fixed : ι→Fin 6→ℝ),
    2≤P → 0≤Λ → (∀ i, 0<d i) → 0<δ →
    OriginalGaussWindowMargins s δ → s.launchNorm≤P^B₀ → (P^B₀)⁻¹≤δ →
    s.defectOut≤(P^defect)⁻¹ →
    0<d₁ → d₁≤1 → (∀ i, 0<D i) → (∀ i, (D i)⁻¹≤2*d₁⁻¹) → B.val=Matrix.diagonal D →
    let T := P^(B₀+5)*d₁⁻¹
    (∀ i, Measurable (fun F => point F i)) →
    (∀ i, Measurable (fun F => root F i)) →
    (∀ i, MeasurableSet {F | active F i}) →
    (∀ F i, active F i → gaussOriginalInner F (m-1) 0 B d s
      (gaussModelsAt (gaussStoppedQuadraticFamily k (m-1) bounds)
        (gaussCutPhaseParams F 0 B s d 0 0 0 T)) (point F i) (root F i) ∧
      relativeMatrixSize (originalGaussLiftFrame (n:=m-1) F (point F i) (root F i)) (fixed i)≤P^e) →
    (∀ i S, (2:ℝ)≤S →
      ((Finset.univ.filter (fun j =>
        ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j)≤S)).card : ℝ)≤Λ*S^Epack) →
    ∃ (Piece : Type) (Assign : CoefficientSpace k→ι→Piece→Prop)
      (data : Piece→GaussCommonPieceData (CoefficientSpace k)),
      (∀ i p, MeasurableSet {F | Assign F i p}) ∧
      (∀ F i, active F i → ∃! p, Assign F i p) ∧
      (∀ F i p, Assign F i p → active F i) ∧
      (∃ q : ℕ, (∀ F, {p | ∃ i, Assign F i p}.Finite ∧
          ({p | ∃ i, Assign F i p}.ncard : ℝ)≤P^q*(planarLogSize T)^q) ∧
        ∀ (source : Set (CoefficientSpace k)) (i : ι) (p : Piece) (L W : ℝ),
          ∃ schema : GaussCenterlineSchema,
          ∃ G : GaussAssignedVolumeGeometry k m P L W q e bounds B d s T schema,
            G.phases=gaussAssignedFixedScalePhases Assign data source i p L W ∧ G.anchor=fixed i ∧
            G.strip=(data p).strip ∧ G.width=(data p).stripWidth ∧ G.root=(data p).root ∧
            G.chartDomain=(data p).chartDomain ∧ G.region=(data p).endpointRegion ∧
            ∀ F∈G.phases, 1≤W ∧ W≤L) ∧
      ∀ (source : Set (CoefficientSpace k)) (i : ι) (L W : ℝ), 1≤W → W≤L →
      ∀ (Uwin : GaussFixedPhaseWindow k P winSize winDegree winPow),
      let A := gaussAssignedAllPiecesAtScale Assign data source i L W
      (∀ F∈A, StoppedGaussModelBounds bounds (gaussCutPhaseParams F 0 B s d 0 0 0 T) (P^b)) →
      (∀ F∈A, originalUpperCoefficientPullback F (fixed i)∈Uwin.phases) →
      volume ((fun F => originalUpperCoefficientPullback F (fixed i)) '' A) ≤
        ENNReal.ofReal (P^C*(L*W)^(-(GaussExponentMargins.chiR k+4))) := by
  classical
  obtain ⟨defect,hd,hVolume⟩ := original_all_piece_gauss_coefficient_volume_fixed k m b (by omega) hm hmk
    hDD hCell hHardt hPath hQE hQuant hNash hPiece
  refine ⟨defect,hd,?_⟩
  intro B₀ e Epack winSize winDegree winPow bounds
  obtain ⟨q,hq,Tag,hFinite,schema,hGeom⟩ := published_stopped_gauss_fixed_scale_geometry.{v} hm hmk
    hBez hDD hCAD hCell hCover hHardt hPlain hQE hPiece hMono B₀ e Epack bounds
  letI : Finite Tag := hFinite
  letI : Fintype Tag := Fintype.ofFinite Tag
  choose losses hLoss using fun t : Tag => hVolume q e winSize winDegree winPow (schema t)
  let N := Finset.univ.sup losses
  obtain ⟨c,hc⟩ := uniform_constant_le_power (2*(Fintype.card Tag:ℝ))
  refine ⟨c+N,?_⟩
  intro ι _ B D d s δ P Λ d₁ point root active fixed hP hΛ hd hδ hGap hLaunch hRadius hDef hd₁ hdOne hD hInv hB T
    hPoint hRoot hActive hInner hPack
  obtain ⟨Piece,Assign,data,tag,hMeas,hUnique,hAct,hCount,hPieces⟩ := hGeom ι B D d s δ P Λ d₁ point root active fixed
    hP hΛ hd hδ hGap hLaunch hRadius hd₁ hdOne hD hInv hB hPoint hRoot hActive hInner hPack
  refine ⟨Piece,Assign,data,hMeas,hUnique,hAct,⟨q,hCount,fun source i p L W => ⟨schema (tag p),hPieces source i p L W⟩⟩,?_⟩
  intro source i L W hW hWL Uwin A hBounds hWindow
  let E (t : Tag) : Set (CoefficientSpace k) := {F | ∃ p,tag p=t ∧ F∈gaussAssignedFixedScalePhases Assign data source i p L W}
  let pull (F : CoefficientSpace k) := originalUpperCoefficientPullback F (fixed i)
  let U := (L*W)^(-(GaussExponentMargins.chiR k+4))
  have hP₀ : 0<P := by linarith
  have hP₁ : 1≤P := by linarith
  have hW₀ : 0<W := by linarith
  have hL₁ : 1≤L := hW.trans hWL
  have hS : 1≤L*W := one_le_mul_of_one_le_of_one_le hL₁ hW
  have hK : 1≤L/W := (one_le_div hW₀).mpr hWL
  have hU : 0≤U := Real.rpow_nonneg (by linarith only [hS]) _
  have hEA (t : Tag) : E t⊆A := fun F ⟨p,_,hp⟩ => ⟨p,hp⟩
  have hCover : pull '' A⊆⋃ t,pull '' E t := by
    rintro _ ⟨F,⟨p,hp⟩,rfl⟩
    exact mem_iUnion.mpr ⟨tag p,F,⟨p,rfl,hp⟩,rfl⟩
  have hMargins := GaussExponentMargins.gauss_exponent_margins_stage.2.2.2 k m (by omega) hm (by omega)
  have hβ := (hMargins.2.2.1 hk).2.2
  have hterm (t : Tag) (γ : ℝ) (hγ : 0≤γ) :
      P^(losses t)*((L*W)^(-beta k m)*(L/W)^(-γ)) ≤ P^N*U := by
    apply mul_le_mul (pow_le_pow_right₀ hP₁ (Finset.le_sup (f:=losses) (Finset.mem_univ t))) _
      (by positivity) (by positivity)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (by linarith only [hS]) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hK (neg_nonpos.mpr hγ))).trans
      (Real.rpow_le_rpow_of_exponent_le hS (neg_le_neg hβ.le))
  have pieceBound (t : Tag) : volume (pull '' E t) ≤ ENNReal.ofReal (2*(P^N*U)) := by
    have hV := hLoss t P L W hP hW hWL bounds B d s T hDef hGap.normalOut hGap.curvatureOut (E t) (fixed i) Uwin (by
      intro F hF
      obtain ⟨p,ht,hm⟩ := hF
      subst t
      obtain ⟨G,hPh,hAn,_⟩ := hPieces source i p L W
      exact ⟨G,hPh.symm ▸ hm,hAn,fun f hf => ⟨p,rfl,hPh ▸ hf⟩⟩)
      (fun f hf => hBounds f (hEA t hf)) (fun f hf => hWindow f (hEA t hf))
    apply hV.trans
    calc
      _ ≤ ENNReal.ofReal (P^N*U)+ENNReal.ofReal (P^N*U) := add_le_add
        (ENNReal.ofReal_le_ofReal (hterm t _ hMargins.2.2.2.2.1.le))
        (ENNReal.ofReal_le_ofReal (hterm t _ hMargins.2.2.2.2.2.le))
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul]
  calc
    volume (pull '' A) ≤ ∑ t,volume (pull '' E t) := (measure_mono hCover).trans (measure_iUnion_fintype_le volume _)
    _ ≤ ∑ _ : Tag, ENNReal.ofReal (2*(P^N*U)) := Finset.sum_le_sum fun t _ => pieceBound t
    _ = ENNReal.ofReal ((2*(Fintype.card Tag:ℝ))*(P^N*U)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp [nsmul_eq_mul]; congr 1; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [pow_add]
      change _ ≤ (P^c*P^N)*U
      rw [mul_assoc (P^c)]
      exact mul_le_mul_of_nonneg_right (hc P hP) (by positivity)

end PaperI.GaussVolume
