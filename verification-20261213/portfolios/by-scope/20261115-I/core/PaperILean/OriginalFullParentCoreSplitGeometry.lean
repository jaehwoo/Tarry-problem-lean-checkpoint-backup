import PaperILean.OriginalFullParentCoreAbsoluteFrames

/-! I906 uses model-box tolerances determined in the relative, centered
coordinates. The absolute frame ceiling enters only the closure step. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric PaperI.BoundedCharacteristic
open scoped Matrix Classical

theorem model_box_split_produces_roots (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (k m : ℕ) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∀ (D : CoreModelDatum k) (F : CoefficientSpace k) (g : Fin 6 → ℝ)
      (H T M δ τ a : ℝ) (q : PhysicalSpace) (C : PositiveFrame) (e : Fin 3 → ℝ),
      2≤m → m≤k/2 → 1≤H → 0≤M → 0<τ → 0<a →
      CoreInnerModelWithAbsoluteBound D F (m-1) H T δ g →
      physicalEuclideanNorm q≤H → matrixFullHSNorm C.val≤H →
      HasFrameSingularValues C e → e 0≤e 1 → e 1≤e 2 →
      (∀ u : PhysicalSpace, a^2*physicalEuclideanNorm u^2 ≤ coefficientEuclideanNorm
        (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2 +
        physicalEuclideanNorm (C.val *ᵥ u)^2) →
      δ≤originalModelBoxThreshold k (m-1) Ca Cp Cc H (1+M) (τ/2) →
      ∃ b d : OriginalComplexNullParameters → ℂ,
        OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase (m-1) 2 D.r D.B D.gamma
          H (1+M) δ Ca Cp (τ/2) q C e a b d ∧
        ∀ p ∈ closedBall (0 : Plane) (20*(1+M)),
          originalModelBoxCompleteOuter (originalUpperCoefficientPullback F g) D.phase (m-1)
            D.r D.B D.gamma H (1+M) Cp τ a q C e b d p := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hbox⟩ := model_box_produces_full_local_certificate hIFT hCauchy k m
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro D F g H T M δ τ a q C e hm hmK hH hM hτ ha hI hq hC he hE₀ hE₁ hs hδ
  let n := m-1
  let J := originalUpperCoefficientPullback F g
  obtain ⟨_,hRows,hCond,hDef,hJn,hJm⟩ := hI
  have h0 : originalUpperAffineComp g 0 = g := by
    ext i; fin_cases i <;> simp [originalUpperAffineComp]
  have hRows0 : originalNullFrameRows J n 0 := by
    rw [show J=originalUpperCoefficientPullback F g from rfl,
      originalNullFrameRows_pullback F n (by dsimp [n]; omega) g,h0]
    exact hRows
  have hJ : originalUpperCoefficientPullback J 0 = J := by
    change originalUpperCoefficientPullback (originalUpperCoefficientPullback F g) 0 =
      originalUpperCoefficientPullback F g
    rw [originalUpperCoefficientPullback_comp,h0]
  have hI0 : CoreInnerModelAt D J n H δ 0 := by
    change ‖(0 : Fin 6 → ℝ)‖ ≤ H ∧ originalNullFrameRows J n 0 ∧ D.conditioned n H ∧
      coefficientEuclideanNorm (originalUpperCoefficientPullback J 0-D.phase) ≤ δ ∧
        originalNormalPhase (originalUpperCoefficientPullback J 0) (n+1) 0≠0 ∧
        normalSecondForm (originalUpperCoefficientPullback J 0) n 0 ![0,0,1] ![0,1,0]≠0
    rw [hJ]
    exact ⟨by simpa using zero_le_one.trans hH,hRows0,hCond,hDef,hJn,hJm⟩
  have hs0 : ∀ u : PhysicalSpace, a^2*physicalEuclideanNorm u^2 ≤ coefficientEuclideanNorm
        (directionalCoefficientMap k u (originalUpperCoefficientPullback J 0))^2 +
        physicalEuclideanNorm (C.val *ᵥ u)^2 := by
    simpa only [hJ] using hs
  obtain ⟨b,d,hrts,_,hOuter⟩ := (hbox D J 0 H M δ τ a q C e hm hmK hH hM
    hτ ha hI0 hq hC he hE₀ hE₁ hs0).2 hδ
  exact ⟨b,d,by simpa only [hJ] using hrts,by simpa only [hJ] using hOuter⟩

theorem actual_core_split_boxes_and_closure {k : ℕ}
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∀ (F : CoefficientSpace k) (S : Set (Fin 6 → ℝ)) (q : PhysicalSpace) (C : PositiveFrame)
      (W : CoreOuterThresholds) (H T M δ τ a : ℝ),
      1≤H → 0≤T → 0≤M → 0<τ → 0<a →
      δ≤originalModelBoxThreshold k (m-1) Ca Cp Cc H (1+M) (τ/2) →
      modelBoxRateFactor k (m-1) Ca H (1+M)*δ≤1 →
      (∀ g ∈ S, ChosenCoreWindows F q C g H (1+M) τ a Cp W) →
      let n := m-1
      let A := {g | g ∈ S ∧ ∃ D : CoreModelDatum k, CoreInnerModelWithAbsoluteBound D F n H T δ g}
      let E := {g | CoreOuterFrame F n q C W H g}
      (∀ p ∈ closure A, p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M) ∧
      (∀ g ∈ A, ∀ D : CoreModelDatum k, CoreInnerModelWithAbsoluteBound D F n H T δ g →
        ∃ e : Fin 3 → ℝ, ∃ b d : OriginalComplexNullParameters → ℂ,
          OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2 D.r D.B D.gamma
            H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter q C g)
            (originalModelBoxPhysicalFrame C g) e a b d ∧
          ∀ p : Plane, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
            originalFrameModelChart g D.r D.B D.gamma b d p ∈ E ∧
            |originalFrameModelChart g D.r D.B D.gamma b d p 3-g 3|≤
              originalModelBoxOuterSlope H (1+M) ∧
            originalFrameRateControl g D.gamma d p (10*(modelBoxRateFactor k n Ca H (1+M)*δ)) (H+2)) := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hbox⟩ := model_box_split_produces_roots hIFT hCauchy k m
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro F S q C W H T M δ τ a hH hT hM hτ ha hδ hSmall hWin
  dsimp only
  let n := m-1
  let A := {g | g ∈ S ∧ ∃ D : CoreModelDatum k, CoreInnerModelWithAbsoluteBound D F n H T δ g}
  let E := {g | CoreOuterFrame F n q C W H g}
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hw (g : Fin 6 → ℝ) (hg : g ∈ S) (D : CoreModelDatum k)
      (hD : CoreInnerModelWithAbsoluteBound D F n H T δ g) :
      ∃ e : Fin 3 → ℝ, ∃ b d : OriginalComplexNullParameters → ℂ,
        OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2 D.r D.B D.gamma
          H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter q C g)
          (originalModelBoxPhysicalFrame C g) e a b d ∧
        ∀ p, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
          originalFrameModelChart g D.r D.B D.gamma b d p ∈ E ∧
          |originalFrameModelChart g D.r D.B D.gamma b d p 3-g 3|≤
            originalModelBoxOuterSlope H (1+M) := by
    have hW := hWin g hg
    obtain ⟨e,he,hE₀,hE₁,hW'⟩ := hW.shape
    obtain ⟨b,d,hDbox,hFull⟩ := hbox D F g H T M δ τ a _ _ e
      hm hmK hH hM hτ ha hD hW.center hW.matrix he hE₀ hE₁ hW.stop hδ
    refine ⟨e,b,d,hDbox,?_⟩
    intro p hp
    have hF := hFull _ (ball_subset_closedBall hp)
    refine ⟨original_model_box_actual_outer_frame D g q C e H (1+M) δ Ca Cp τ a b d hDbox hD.2.2.1
      hH (by linarith) hn hτ W _ hp hF hW' hW.center hW.matrix,?_⟩
    rw [originalFrameModelChart_slope,add_sub_cancel_left]
    exact hF.2.2.2.2.2.1
  constructor
  · apply actual_core_closure_buffer_absolute (n := n) (N := 2) F A E H T M δ Ca hn hH hT hM hSmall
    rintro g ⟨hg,D,hD⟩
    obtain ⟨e,b,d,hData,hOut⟩ := hw g hg D hD
    exact ⟨hD.2.1,hD.1,D,Cp,τ/2,a,originalModelBoxPhysicalCenter q C g,originalModelBoxPhysicalFrame C g,
      e,b,d,hD.2.2.1,hData,fun p hp => (hOut p hp).1⟩
  · rintro g ⟨hg,_⟩ D hD
    obtain ⟨e,b,d,hd,hOut⟩ := hw g hg D hD
    refine ⟨e,b,d,hd,fun p hp => ⟨(hOut p hp).1,(hOut p hp).2,?_⟩⟩
    exact (original_model_box_rate_bounds hd hD.2.2.1.2.2.2.1 hSmall
      (modelCenterChart (g 3) (tangentPoint g) p) hp).2

end PaperI.FullParentCore
