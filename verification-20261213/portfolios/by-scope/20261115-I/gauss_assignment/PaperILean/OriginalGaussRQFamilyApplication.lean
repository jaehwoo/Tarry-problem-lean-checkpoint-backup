import PaperILean.OriginalGaussRQApplication
import PaperILean.OriginalGaussRQFamilyParameters

/-! Uniform original Gauss assignment before any numerical comparator or
physical bin specialization, retaining all actual outer model tests. -/
noncomputable section
namespace PaperI
open Set Metric MeasureTheory FirstOrder SectionIntervalTransport FixedDRelativeStage
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
universe u v

/-- The geometric application, retaining the literal compact comparator, all
inner and outer windows, and the physical initial comparison on every index. -/
theorem published_gauss_RQ_family_assignment {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition) (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N B₀ e E : ℕ)
    (family : GaussRQModelFamily k) (hModels : (univ : Set ℝ).Definable Language.ring family) :
    ∃ C : ℕ, 0 < C ∧
    ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Fintype ι]
      (F : Ω → CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame)
      (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ) (K δ T P Λ : ℝ)
      (point root : Ω → ι → OriginalGaussPlane) (active : Ω → ι → Prop) (fixed : ι → Fin 6 → ℝ),
    2 ≤ P → 0 ≤ T → 0 ≤ Λ → (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ →
    OriginalGaussWindowMargins s δ → s.launchNorm ≤ P^B₀ → K ≤ P^B₀ → (P^B₀)⁻¹ ≤ δ →
    Measurable F → (∀ i, Measurable (fun ω => point ω i)) → (∀ i, Measurable (fun ω => root ω i)) →
    (∀ i, MeasurableSet {ω | active ω i}) →
    (∀ ω i, active ω i → gaussOriginalInner (F ω) (m-1) q B d s
        (gaussModelsAt family (gaussCutPhaseParams (F ω) q B s d 0 0 0 T)) (point ω i) (root ω i) ∧
      point ω i ∈ planarCoordinateBox T ∧ relativeMatrixSize
        (originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)) (fixed i) ≤ P^e) →
    (∀ i S, (2:ℝ) ≤ S → ((Finset.univ.filter (fun j =>
      ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ) ≤ Λ*S^E) →
    ∃ (Piece : Type) (Assign : Ω → ι → Piece → Prop) (data : Piece → GaussCommonPieceData Ω),
      (∀ i p, MeasurableSet {ω | Assign ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, Assign ω i p) ∧
      (∀ ω i p, Assign ω i p → active ω i) ∧
      ∀ ω, {p : Piece | ∃ i, Assign ω i p}.Finite ∧
        ({p : Piece | ∃ i, Assign ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize T)^C ∧
        ∀ p i, Assign ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ D.S ω/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          {j | Assign ω j p}.Finite ∧ ({j | Assign ω j p}.ncard : ℝ) ≤ P^C*Λ*D.S ω ∧
          IsOpen (D.chartDomain ω) ∧ ContinuousOn (D.root ω) (D.chartDomain ω) ∧
          D.root ω (point ω i) = root ω i ∧
          strip ⊆ (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' (D.chartDomain ω) ∧ strip ⊆ D.endpointRegion ω ∧
          (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2 → ℝ)) z
            D.root ω a ∈ originalGaussRegularRootSet (F ω) (m-1) (a 0) (a 1) ∧
            gaussOriginalOuter (F ω) (m-1) q B d s
              (gaussModelsAt family (gaussCutPhaseParams (F ω) q B s d 0 0 0 T)) a (D.root ω a)) ∧
          let S := originalGaussCandidateProjection (fun _ : Unit => fixed i)
            (fun _ => {g | originalGaussProjection g ∈ D.endpointRegion ω})
          volume S ≤ ENNReal.ofReal (P^C*L^2) ∧ volume S ≠ ⊤ ∧ volume.real S ≤ P^C*L^2 := by
  classical
  let family' := gaussRadiusIndependentFamily family
  have hFamily' := gauss_radiusIndependentFamily_definable family hModels
  obtain ⟨C₀,L₀,A₀,hC₀,hL₀,hA₀,J,tags,hAtlas⟩ := published_gauss_family_common_buffered_atlas hm hmk
    hBez hCAD hCover hPlain hQE hMono family' hFamily' 
  obtain ⟨C₁,L₁,A₁,hC₁,hL₁,hA₁,hPack⟩ := gauss_original_RQ_indexed_packing.{v} k hBez
  obtain ⟨c,hc,hWidth⟩ := gauss_assignment_width_uniform hC₀ hL₀ hA₀ hC₁ hL₁ hA₁ B₀
  let Z := (k-m+1)*((k-m+1)-1)
  let eLoc := Z+(2*e+14)*E
  have hDomain (j : Fin J) := hQE.finite_sign_description _ (tags j).domain_def
  obtain ⟨M,hM,hAssign⟩ := gauss_common_I1242_output.{u,v} hDD hCAD hCell hHardt hQE hPiece hMono
    N (c:ℝ) (eLoc:ℝ) (fun j => (tags j).domain) hDomain
  let C := 2*M+(2*e+6)+1
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro Ω ι _ _ F q B s d K δ T P Λ point root active fixed hP hT hΛ hd hK hδ hKδ hGap hH hKpow hδpow
    hF hPoint hRoot hActive hInner hOriginal
  let width := P^(-(c:ℝ))
  let r := 4*width
  let R := gaussRQRadius C₀ L₀ A₀ s K δ
  let ρ := gaussRQDisc C₀ s K δ
  obtain ⟨hw,hr1,hrR,hPackWidth⟩ := hWidth s K δ P hP hGap.launchNorm hK hH hKpow hδpow
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 := hr1
  let p (ω : Ω) := gaussCutPhaseParams (F ω) q B s d r R ρ T
  have hp : Measurable p := by
    apply measurable_pi_lambda
    rintro ((((i|i)|i)|i)|i)
    · exact (measurable_pi_apply i).comp hF
    all_goals exact measurable_const
  let models (ω : Ω) := gaussModelsAt family (gaussCutPhaseParams (F ω) q B s d 0 0 0 T)
  let outer (ω : Ω) := gaussOriginalOuter (F ω) (m-1) q B d s (models ω)
  let gauss (ω : Ω) (i : ι) := originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)
  let witness (ω : Ω) (i : ι) := Sum.elim (p ω)
    (Sum.elim (Sum.elim (originalUpperCoefficientPullback (F ω) (gauss ω i)) (gauss ω i)) (Sum.elim (point ω i) (root ω i)))
  let eligible (ω : Ω) (i : ι) (j : Fin J) := witness ω i ∈ (tags j).eligible
  have hWit (i : ι) : Measurable (fun ω => witness ω i) := by
    exact gauss_measurable_witness (n := m-1) hQE hPlain p hp
      (fun ω => point ω i) (fun ω => root ω i) (hPoint i) (hRoot i)
  have hEligible (i : ι) (j : Fin J) : MeasurableSet {ω | eligible ω i j} := by
    have h := hasPolynomialSignDescription_borel (hQE.finite_sign_description _ (tags j).eligible_def)
    rw [← BorelSpace.measurable_eq] at h
    exact hWit i h
  have h (ω : Ω) := hAtlas (F ω) q B s d K δ r T hd hK hδ hKδ hGap hr hrR
  choose chart hDomain' hEl using h
  have hb (ω : Ω) (i : ι) (j : Fin J) (hi : active ω i) (hj : eligible ω i j) :
      (chart ω j).Eligible (point ω i) (root ω i) width := by
    have h' := (hEl ω (point ω i) (root ω i) (hInner ω i hi).1 (hInner ω i hi).2.1).1 j hj
    simpa only [r,show 4*width/4=width by ring] using h'
  have hP₁ : 1 ≤ P := by linarith
  have hP₀ : 0 < P := by linarith
  have hDens (ω : Ω) (u : OriginalGaussPlane) :
      let U := {i | active ω i ∧ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i) ∈ planarSquare u width}
      U.Finite ∧ (U.ncard : ℝ) ≤ P^(eLoc:ℝ)*Λ := by
    intro U
    let l := U.toFinset
    have hl (i : ι) : i ∈ l ↔ i ∈ U := Set.mem_toFinset
    have h2 : 2 ≤ P^(2*(e:ℝ)+14) := by
      apply hP.trans
      calc
        P = P^(1:ℝ) := (Real.rpow_one P).symm
        _ ≤ P^(2*(e:ℝ)+14) := Real.rpow_le_rpow_of_exponent_le hP₁ (by linarith [Nat.cast_nonneg (α:=ℝ) e])
    have hOld (i : ι) (_hi : i ∈ l) (S : ℝ) (hS : 2 ≤ S) :
        ((l.filter (fun j => ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ)
          ≤ Λ*S^(E:ℝ) := by
      let pred (j : ι) := ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S
      have hsub : l.filter pred ⊆ Finset.univ.filter pred :=
        Finset.filter_subset_filter pred (Finset.subset_univ l)
      apply (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      simpa only [Real.rpow_natCast] using hOriginal i S hS
    have hSquare := hPack m hm hmk (F ω) q B d s K δ (models ω) hd hK hδ hKδ hGap l (point ω) (root ω) fixed u width
      hPackWidth (fun i hi => (hInner ω i ((hl i).mp hi).1).1) (fun i hi => ((hl i).mp hi).2)
      P (e:ℝ) Λ (E:ℝ) hP hΛ h2 (fun i hi => by
        simpa only [Real.rpow_natCast] using (hInner ω i ((hl i).mp hi).1).2.2) hOld
    have hBezP : (Z:ℝ) ≤ P^Z := ((show (Z:ℝ) ≤ (2:ℝ)^Z by exact_mod_cast (Nat.lt_two_pow_self (n := Z)).le)).trans
      (pow_le_pow_left₀ (by norm_num) hP _)
    refine ⟨U.toFinite,?_⟩
    rw [Set.ncard_eq_toFinset_card U U.toFinite,Set.toFinite_toFinset,Real.rpow_natCast]
    apply hSquare.trans
    rw [show 2*(e:ℝ)+14 = ((2*e+14 : ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast,Real.rpow_natCast,← pow_mul,show eLoc = Z+(2*e+14)*E from rfl,pow_add]
    calc
      _ ≤ P^Z*(Λ*P^((2*e+14)*E)) := mul_le_mul_of_nonneg_right hBezP (by positivity)
      _ = _ := by ring
  obtain ⟨Piece,Assign,data,hAM,hUnique,hBack,hData⟩ := hAssign Ω ι (m-1) F outer (fun j ω => chart ω j)
    p (fun _ => T+r) point root active eligible hp measurable_const hPoint hActive hEligible
    (fun ω i hi => (hEl ω (point ω i) (root ω i) (hInner ω i hi).1 (hInner ω i hi).2.1).2)
    P Λ hP (fun ω => ⟨add_nonneg hT hr.le, hDomain' ω⟩) hb hDens
  have hPC : P^M ≤ P^C := pow_le_pow_right₀ hP₁ (by dsimp [C]; omega)
  refine ⟨Piece,Assign,data,hAM,hUnique,hBack,?_⟩
  intro ω
  obtain ⟨hf,hCount,hD⟩ := hData ω
  have hLog : planarLogSize (T+r) ≤ 2*planarLogSize T := by
    have ht : max 1 (T+r) ≤ 2*max 1 T := by
      refine max_le_iff.mpr ⟨by linarith only [le_max_left (1:ℝ) T],?_⟩
      linarith only [hrle,le_max_left (1:ℝ) T,le_max_right (1:ℝ) T]
    have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left (1:ℝ) (T+r))) ht
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (zero_lt_one.trans_le (le_max_left (1:ℝ) T)))] at hl
    dsimp only [planarLogSize]
    linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),Real.log_nonneg (le_max_left (1:ℝ) T)]
  have hLog' : planarLogSize (T+r) ≤ P*planarLogSize T := hLog.trans
    (mul_le_mul_of_nonneg_right hP (planarLogSize_pos T).le)
  refine ⟨hf,?_,?_⟩
  · refine hCount.trans ?_
    calc
      _ ≤ P^M*(P*planarLogSize T)^M := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (planarLogSize_pos _).le hLog' _) (by positivity)
      _ = P^(2*M)*planarLogSize T^M := by rw [mul_pow,pow_mul]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hP₁ (by dsimp [C]; omega))
        (pow_le_pow_right₀ (planarLogSize_one_le _) (by dsimp [C]; omega))
        (pow_nonneg (planarLogSize_pos _).le _) (by positivity)
  · intro piece i hi D L W strip
    obtain ⟨hW,hWL,hMeas,hArea,hPrep,hFin,hCount,hChart,hRootC,hRootE,hContain,hAttach,hRet,hEnd⟩ := hD piece i hi
    have hL : 0 < L := zero_lt_one.trans_le (hW.trans hWL)
    have hW' : 0 ≤ W := zero_le_one.trans hW
    refine ⟨hW,hWL,hMeas,?_,hPrep.mono_constant hL hPC,hFin,?_,hChart,hRootC,hRootE,hContain,hAttach,hRet,?_⟩
    · exact (div_le_div_of_nonneg_left (mul_nonneg hL.le hW') (by positivity) hPC).trans hArea
    · refine hCount.trans ?_
      change P^M*Λ*L*W ≤ P^C*Λ*(L*W)
      rw [mul_assoc (P^M*Λ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPC hΛ) (mul_nonneg hL.le hW')
    · let fiber (g : Fin 6 → ℝ) := originalGaussProjection g ∈ D.endpointRegion ω
      have hDist := (gauss_chart_loss_of_relative_matrix (fixed i) (gauss ω i)).trans
        (mul_le_mul_of_nonneg_left (hInner ω i (hBack ω i piece hi)).2.2 (by norm_num))
      have hCand := hEnd fixed (gauss ω) (2*P^e) fiber (by positivity) hDist
        (gauss_fixed_normalized_point (n := m-1) (F ω) (point ω i) (root ω i)) (fun g hg => hg)
      have hReduce : Real.pi*(2*P^e+2)^2*L^2 ≤ P^C*L^2 := by
        have he' : 1 ≤ P^e := one_le_pow₀ hP₁
        have hS : (2*P^e+2)^2 ≤ (4*P^e)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [he']) _
        have h64 : (64:ℝ) ≤ P^6 := (by norm_num : (64:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hP _)
        calc
          _ ≤ (4*(4*P^e)^2)*L^2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul Real.pi_le_four hS (sq_nonneg _) (by norm_num)) (sq_nonneg _)
          _ = (64*P^(2*e))*L^2 := by rw [mul_comm 2 e,pow_mul]; ring
          _ ≤ (P^6*P^(2*e))*L^2 := by gcongr
          _ = P^(2*e+6)*L^2 := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp [C]; omega)) (sq_nonneg _)
      exact ⟨hCand.1.trans (ENNReal.ofReal_le_ofReal hReduce),hCand.2.1,hCand.2.2.trans hReduce⟩

end PaperI
