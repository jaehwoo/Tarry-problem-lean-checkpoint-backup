import PaperILean.RankEntryFinalBudget
import PaperILean.RankEntryNormalizedModel
import PaperILean.RankEntryMovedAxisBorel
import PaperILean.RankEntryRelativeChartBorel

/-! I759–771, approximation by rank-four models. The model witness uses
a polynomially enlarged internal comparison window. The stronger same-P
intermediate assertion at I773 is kept separate. -/

namespace PaperI.RankEntryWhole

open Set Metric RankEntrySelection RankEntryFinalBudget RankEntryPowerBudget
open RankEntryActualAxis RankEntryUniformAxis RankEntryUniformSheet RankEntryFrameBounds
open RankEntryNormalizedBounds RankEntryPhysicalStop RankEntryNormalizedModel RankEntryModelShift
open RankEntryTangentComparison

structure NormalizedRankEntry {k : ℕ} (P L : ℝ) (A : ℕ) (J : ℕ → ℕ) (m : ℕ)
    (S : AugmentedState k) (g : Fin 6 → ℝ) : Prop where
  order_bounds : 2 ≤ m ∧ m ≤ k/2
  frame_bound : ‖g‖ ≤ P^A
  stopped : AugmentedTranslationStopped (P^A) (originalGaussAugmentedPullback S.1 S.2.1 S.2.2 g)
  model : ∃ G : CoefficientSpace k, ExactClassifiedPhase G ∧
    coefficientEuclideanNorm (originalUpperCoefficientPullback S.1 g-G) ≤ P^(-L)
  sheet : ∃ d : (Fin 2 → ℝ) → ℝ,
    d 0=0 ∧ fderiv ℝ d 0=0 ∧ ContDiffOn ℝ ⊤ d (ball 0 (1/P^A)) ∧
    (∀ p ∈ ball (0 : Fin 2 → ℝ) (1/P^A),
      originalNormalPhase (originalUpperCoefficientPullback S.1 g) (m-1) ![d p,p 0,p 1]=0 ∧
      1/P^A ≤ |originalNormalPhase (originalUpperCoefficientPullback S.1 g) m ![d p,p 0,p 1]|) ∧
    ∀ N : ℕ, ∀ j ≤ N, ∀ p ∈ ball (0 : Fin 2 → ℝ) (1/P^A), ‖iteratedFDeriv ℝ j d p‖ ≤ P^(J N)
  cover : ∃ g₀ ∈ normalFrameUnitCover (P^A), ‖FullParentCore.relativeFrame g₀ g‖ < 1 ∧
    ‖originalUpperAffineInv (FullParentCore.relativeFrame g₀ g)‖ < 1

private theorem coefficient_le_augmented {k : ℕ} (S : AugmentedState k) :
    coefficientEuclideanNorm S.1 ≤ augmentedStateNorm S := by
  apply (sq_le_sq₀ (coefficientEuclideanNorm_nonneg S.1) (augmentedStateNorm_nonneg S)).mp
  rw [augmentedStateNorm_sq_eq]
  nlinarith [sq_nonneg (physicalAffineNorm S.2)]

private theorem full_cover {P : ℝ} {A : ℕ} (u a b : ℝ) (h : ‖normalFrame u a b‖ ≤ P^A) :
    ∃ g₀ ∈ normalFrameUnitCover (P^A), ‖FullParentCore.relativeFrame g₀ (normalFrame u a b)‖ < 1 ∧
    ‖originalUpperAffineInv (FullParentCore.relativeFrame g₀ (normalFrame u a b))‖ < 1 := by
  let x : Fin 3 → ℝ := ![a,b,u]
  have hx (i : Fin 3) : |x i| ≤ P^A := by
    fin_cases i
    · exact (norm_le_pi_norm (normalFrame u a b) 0).trans h
    · exact (norm_le_pi_norm (normalFrame u a b) 1).trans h
    · exact (norm_le_pi_norm (normalFrame u a b) 2).trans h
  exact normalFrame_mem_relative_unit_cover x hx

private theorem normalize_witness
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    {k : ℕ} {P Q ε L : ℝ} {A : ℕ} {J : ℕ → ℕ}
    (hP : 2 ≤ P) (hQ : 4 ≤ Q) (hPQ : 2*P ≤ Q)
    (C D E Cs : ℝ) (hC : 1 ≤ C) (_hD : 1 ≤ D) (_hE : 1 ≤ E) (hCs : 1 ≤ Cs)
    (hT : frameWindow k C Q ≤ P^A) (hW : stoppedWindow k Cs P (frameWindow k C Q) ≤ P^A)
    (hH : inverseRadius k Q ≤ P^A) (hPiv : 4*Q ≤ P^A) (hRel : D*Q^(2*k+6) ≤ P^A)
    (hDef : E*Q^((2*k)*(k+2)+2*k+7) ≤ P^A)
    (hJet : ∀ N : ℕ, RankEntrySpatialGraph.cauchyConstant hCauchy N*(inverseRadius k Q)^N+
      2*(frameWindow k C Q) ≤ P^(J N))
    (_hε : 0 < ε) (hεL : P^A*ε ≤ P^(-L)) (hε1 : P^A*ε ≤ 1)
    (hcomp : ∀ (F G : CoefficientSpace k) (n : ℕ), n+2 ≤ k →
      ∀ u v : ℝ, |u| ≤ Q → |v| ≤ Q → coefficientEuclideanNorm F ≤ Q → coefficientEuclideanNorm G ≤ Q →
      1/(2*Q) ≤ |originalNormalPhase F (n+1) (axis v)| →
      1/(2*Q) ≤ |originalNormalPhase G (n+1) (axis u)| →
      |v-u| ≤ 2*Q^2*coefficientEuclideanNorm (F-G) →
      let T := frameWindow k C Q
      ‖frame F n v‖ ≤ T ∧ ‖originalUpperAffineInv (frame F n v)‖ ≤ T ∧ ‖frame G n u‖ ≤ T ∧
        (D*Q^(2*k+6)*coefficientEuclideanNorm (F-G) ≤ 1 →
          coefficientEuclideanNorm (originalUpperCoefficientPullback F (frame F n v) -
            originalUpperCoefficientPullback G (frame G n u)) ≤ E*Q^((2*k)*(k+2)+2*k+7)*coefficientEuclideanNorm (F-G)))
    (hstop : ∀ S : AugmentedState k, ∀ g : Fin 6 → ℝ, AugmentedTranslationStopped P S →
       ‖g‖ ≤ frameWindow k C Q → ‖originalUpperAffineInv g‖ ≤ frameWindow k C Q →
       AugmentedTranslationStopped (stoppedWindow k Cs P (frameWindow k C Q))
         (originalGaussAugmentedPullback S.1 S.2.1 S.2.2 g))
    (m : ℕ) (x : AugmentedCoordinateIndex k → ℝ) (w : MovedAxisWitnessIndex k → ℝ)
    (hw : Sum.elim x w ∈ movedAxisWindowRelation k m P Q ε) :
    NormalizedRankEntry P L A J m ((augmentedStateCoordinates k).symm x) (rawMovedAxisNormalizer (m-1) x w) := by
  let S := (augmentedStateCoordinates k).symm x
  let T := (augmentedStateCoordinates k).symm (w ∘ Sum.inl)
  let u := w (Sum.inr 0)
  let v := w (Sum.inr 1)
  let n := m-1
  let f := frame S.1 n v
  let g := frame T.1 n u
  let H := inverseRadius k Q
  let B := frameWindow k C Q
  rcases hw with ⟨hs,hT0,hrank,hclose,hm,hmk,hu,hv,hmove,hmu,hmv⟩
  have hn : n+1=m := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn2 : n+2 ≤ k := by dsimp [n]; omega
  obtain ⟨huz,hup⟩ : originalNormalPhase T.1 n (axis u)=0 ∧
      1/Q ≤ |originalNormalPhase T.1 (n+1) (axis u)| := hmu
  obtain ⟨hvz,hvp⟩ : originalNormalPhase S.1 n (axis v)=0 ∧
      1/(2*Q) ≤ |originalNormalPhase S.1 (n+1) (axis v)| := hmv
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 < P := by linarith
  have hF : coefficientEuclideanNorm S.1 ≤ Q := ((coefficient_le_augmented S).trans hs.1).trans (by linarith)
  have hG : coefficientEuclideanNorm T.1 ≤ Q := ((coefficient_le_augmented T).trans hT0.1).trans hPQ
  have hδ : coefficientEuclideanNorm (S.1-T.1) ≤ ε := ((coefficient_le_augmented (S-T)).trans_lt hclose).le
  have hp : 1/(2*Q) ≤ 1/Q := one_div_le_one_div_of_le hQ0 (by linarith)
  change |u|+1 ≤ Q at hu
  obtain ⟨hf,hfi,hg,hco⟩ := hcomp S.1 T.1 n hn2 u v (by linarith) hv hF hG hvp (hp.trans hup) hmove
  have hsmall : D*Q^(2*k+6)*coefficientEuclideanNorm (S.1-T.1) ≤ 1 :=
    (mul_le_mul hRel hδ (coefficientEuclideanNorm_nonneg _) (by positivity)).trans hε1
  have hnear := (hco hsmall).trans ((mul_le_mul hDef hδ (coefficientEuclideanNorm_nonneg _) (by positivity)).trans hεL)
  have hBpos : 0 < frameWindow k C Q := by unfold frameWindow; positivity
  have hphysical := original_augmentedTranslationStopped_mono (by
     unfold stoppedWindow; positivity) hW _ (hstop S f hs hf hfi)
  obtain ⟨d,h0,h1,hsmooth,hbranch,hder⟩ := actual_centered_sheet_on_common_radius hIFT hCauchy S.1 n hn1 (by omega)
    v Q B hQ hv hF hf hvz hvp
  have hH0 : 0 < H := by
    unfold H inverseRadius commonVariation
    have hK : 0 ≤ (Fintype.card (MonomialIndex k) : ℝ)*((k : ℝ)+1)^(k+1)*(3*(k : ℝ))*(Q+1)^(3*k)*Q := by positivity
    positivity
  have hsub : ball (0 : Fin 2 → ℝ) (1/P^A) ⊆ ball 0 (1/H) :=
    ball_subset_ball (one_div_le_one_div_of_le hH0 hH)
  change NormalizedRankEntry P L A J m S f
  refine ⟨⟨hm,hmk⟩,hf.trans hT,hphysical,?_,?_,?_⟩
  · refine ⟨originalUpperCoefficientPullback T.1 g,?_,hnear⟩
    exact separately_centered_exact_model (by linarith) T hT0 hrank u _ _
  · refine ⟨d,h0,h1,hsmooth.mono hsub,?_,?_⟩
    · intro p hp'
      obtain ⟨hzero,hpiv⟩ := hbranch p (hsub hp')
      rw [hn] at hpiv
      exact ⟨hzero,(one_div_le_one_div_of_le (by positivity) hPiv).trans hpiv⟩
    · intro N j hj p hp'
      exact (hder N j hj p (hsub hp')).trans (hJet N)
  · exact full_cover v _ _ (hf.trans hT)

theorem original_rank_four_approximation
    (hQE : PublishedRealSemialgebraicity) (hChoice : PublishedSemialgebraicDefinableChoice)
    (hPuiseux : PublishedSemialgebraicPuiseuxTail) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (k : ℕ) : ∃ A : ℕ, ∃ J : ℕ → ℕ, ∀ L : ℝ, 1 ≤ L → ∃ C : ℝ, 0 < C ∧
      ∀ P : ℝ, 2 ≤ P →
        ∃ Q ε : ℝ, 4 ≤ Q ∧ 0 < ε ∧ P^A*ε ≤ P^(-L) ∧
        ∃ w : ∀ m : Fin (k/2+1), MovedAxisDomain k P Q ε m → MovedAxisWitnessIndex k → ℝ,
          ((normalFrameUnitCover (P^A)).card : ℝ) ≤ P^(3*A+9) ∧
          (∀ m : Fin (k/2+1),
            MeasurableSet (MovedAxisDomain k P Q ε m) ∧ Measurable (w m) ∧
            Measurable (fun x => rawMovedAxisNormalizer (m.val-1) x.val (w m x)) ∧
            (∀ x, Sum.elim x.val (w m x) ∈ movedAxisWindowRelation k m.val P Q ε ∧
              (∀ j < m, x.val ∉ projectionDomain (movedAxisCandidates k P Q ε j)) ∧
              ∀ y, Sum.elim x.val y ∈ movedAxisWindowRelation k m.val P Q ε →
                w m x (Sum.inr 1) ≤ y (Sum.inr 1)) ∧
            (∀ x, NormalizedRankEntry P L A J m.val ((augmentedStateCoordinates k).symm x.val)
              (rawMovedAxisNormalizer (m.val-1) x.val (w m x))) ∧
            (∀ x, ∃ b ≤ k-(m.val-1),
              rootOrdinal (actualAxisRootRelation k (m.val-1) (1/(2*Q)))
                (actualPhaseCoordinates x.val) (w m x (Sum.inr 1)) b) ∧
            (∀ b, MeasurableSet {x : MovedAxisDomain k P Q ε m |
              rootOrdinal (actualAxisRootRelation k (m.val-1) (1/(2*Q)))
                (actualPhaseCoordinates x.val) (w m x (Sum.inr 1)) b}) ∧
            (∃ (c : Fin (normalFrameUnitCover (P^A)).card → (Fin 6 → ℝ))
              (label : MovedAxisDomain k P Q ε m → Fin (normalFrameUnitCover (P^A)).card → Prop),
              (∀ i, c i ∈ normalFrameUnitCover (P^A)) ∧
              (∀ i, MeasurableSet {x | label x i}) ∧
              (∀ x i, label x i ↔ relativeUnitChart (c i) (rawMovedAxisNormalizer (m.val-1) x.val (w m x)) ∧
                ∀ j < i, ¬ relativeUnitChart (c j) (rawMovedAxisNormalizer (m.val-1) x.val (w m x))) ∧
              ∀ x, ∃! i, label x i) ∧
            ∀ {ι : Type} [MeasurableSpace ι] (j : ι) (weight : ι → ℝ),
              Measurable (fun x => ((j,weight j),rawMovedAxisNormalizer (m.val-1) x.val (w m x)))) ∧
          ∀ S : AugmentedState k, AugmentedTranslationStopped P S →
            P^(-C) ≤ augmentedOrbitSingularValues k S 4 ∨
              ∃ m : Fin (k/2+1), augmentedStateCoordinates k S ∈ MovedAxisDomain k P Q ε m := by
  classical
  obtain ⟨B,hB,haxis⟩ := original_uniform_moved_axis_window hQE hChoice hPuiseux k
  obtain ⟨Cf,D,E,hCf,hD,hE,hcmp⟩ := conditioned_normalizer_bounds k
  obtain ⟨Cs,hCs,hstop⟩ := complete_original_stop_after_normalizer k
  obtain ⟨A,J,hbudget⟩ := uniform_final_budgets hCauchy k B hCf hD hE hCs
  refine ⟨A,J,?_⟩
  intro L hL
  obtain ⟨N,haccuracy⟩ := choose_accuracy B hB A L hL
  obtain ⟨C,hC,hspectral⟩ := haxis N
  refine ⟨C,hC,?_⟩
  intro P hP
  let Q := P^B
  let ε := (Q^(N+8))⁻¹
  have hQ : 4 ≤ Q := by
    have hh : (2:ℝ)^2 ≤ P^2 := pow_le_pow_left₀ (by norm_num) hP _
    norm_num at hh
    exact hh.trans (pow_le_pow_right₀ (by linarith) hB)
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 < P := by linarith
  have hPQ : 2*P ≤ Q := (by nlinarith : 2*P ≤ P^2).trans (pow_le_pow_right₀ (by linarith) hB)
  have hT1 : 1 ≤ frameWindow k Cf Q := one_le_mul_of_one_le_of_one_le hCf (one_le_pow₀ (by linarith))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨hT,hW,hH,hPivot,hRel,hDef,hJets⟩ := hbudget P hP
  obtain ⟨hεL,hε1⟩ := haccuracy P hP
  let W (m : Fin (k/2+1)) := movedAxis_normalizer_borel hQE hHardt hP hQ0 hε m
  choose w hw using W
  refine ⟨Q,ε,hQ,hε,hεL,w,normalFrameUnitCover_power hP A,?_,?_⟩
  · intro m
    obtain ⟨hwm,hwdata,hframe,hord,hBorel⟩ := hw m
    have hDomain : MeasurableSet (MovedAxisDomain k P Q ε m) := by
      exact firstOrderDomain_measurable hQE (movedAxisCandidates k P Q ε)
        (fun j => movedAxisWindowRelation_definable k j.val hP hε) m
    have hNormalized (x : MovedAxisDomain k P Q ε m) :
        NormalizedRankEntry P L A J m.val ((augmentedStateCoordinates k).symm x.val)
          (rawMovedAxisNormalizer (m.val-1) x.val (w m x)) := by
      exact normalize_witness hIFT hCauchy hP hQ hPQ Cf D E Cs hCf hD hE hCs hT hW hH hPivot hRel hDef hJets
        hε hεL hε1 (fun F G n hn u v hu hv hF hG hp hq hmove =>
          hcmp F G n hn Q u v hQ hu hv hF hG hp hq hmove)
        (hstop P (frameWindow k Cf Q) hP hT1) m.val x.val (w m x) (hwdata x).1
    refine ⟨hDomain,hwm,hframe,hwdata,hNormalized,hord,hBorel,?_,?_⟩
    · exact normalFrame_first_relativeChart_borel hframe (P^A) fun x => (hNormalized x).cover
    · intro ι _ j weight
      exact movedAxis_normalizer_index_weight m j weight hframe
  · intro S hs
    rcases hspectral P hP S hs with hreg|⟨T,m,u,v,hT0,hrank,hnear,hm,hmk,hu,hmove,hv,huz,hvz,hup,hvp⟩
    · exact Or.inl hreg
    right
    let j : Fin (k/2+1) := ⟨m,by omega⟩
    let w0 : MovedAxisWitnessIndex k → ℝ := Sum.elim (augmentedStateCoordinates k T) ![u,v]
    have hn : m-1+1=m := by omega
    have hmem : Sum.elim (augmentedStateCoordinates k S) w0 ∈ movedAxisWindowRelation k j.val P Q ε := by
      change AugmentedTranslationStopped P ((augmentedStateCoordinates k).symm (augmentedStateCoordinates k S)) ∧ _
      have hmw : (augmentedStateCoordinates k).symm
          ((Sum.elim (augmentedStateCoordinates k S) w0) ∘ Sum.inr ∘ Sum.inl) = T := by
        simp [w0,Function.comp_def]
      simp only [movedAxisWindowRelation,mem_setOf_eq,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
        LinearEquiv.symm_apply_apply,w0,j,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
      refine ⟨hs,hT0,hrank,hnear,hm,hmk,hu,hv,hmove,?_,?_⟩
      · exact ⟨huz,by simpa [hn] using hup⟩
      · exact ⟨hvz,by simpa [hn] using hvp⟩
    have hproj : augmentedStateCoordinates k S ∈ projectionDomain (movedAxisCandidates k P Q ε j) := ⟨w0,hmem⟩
    have hu0 : augmentedStateCoordinates k S ∈ ⋃ j, projectionDomain (movedAxisCandidates k P Q ε j) :=
      mem_iUnion.mpr ⟨j,hproj⟩
    rw [← (firstOrderDomain_partition (movedAxisCandidates k P Q ε)).2] at hu0
    exact mem_iUnion.mp hu0

end PaperI.RankEntryWhole
