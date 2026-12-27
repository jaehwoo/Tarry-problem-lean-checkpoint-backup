import ARank

open Set RegularIntervalPreparation
noncomputable section
namespace PaperI
open GlobalChart RegularSectionDifferential OriginalNets
open scoped Classical
theorem ordered_nets (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a d v γ : ℕ) (t β : ℝ) (Z : Agenda k)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    m - 1 + 1 = m ∧ ∃ T : Parameters k, T.rank = ChartSelection.normalRank hQE k a ha ∧ 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ P δ : ℝ, 2 ≤ P → 0 < δ → δ ≤ 1 →
        (∀ R : Fin 3 → ℝ, (∀ i, δ ≤ R i) → (∀ i, R i ≤ 1) →
          ∃! b : RQBins.Bin δ, ∀ i, RQBins.scale b i ≤ R i ∧ R i < 2 * RQBins.scale b i) ∧
        ∃ F : Charts T r a P δ, ∃ A : Universal F (P^a),
          Result T Z r (m-1) a d v γ t β P δ F A ∧ AllOriginal A δ ∧
          BinCounts (ρ:=RQBins.Bin δ) A P δ γ T.piecePower (T.classPower+3) := by
  obtain ⟨T,hfix,hu,hrank,hgrid,hvol,hpool,ht⟩ :=
    regular_preparation_fixed hCAD hCell hQE k (m-1) r a d v γ t β Z hr ha
  refine ⟨Nat.sub_add_cancel hm,T,hfix,hu,hrank,hgrid,hvol,hpool,?_⟩
  intro P δ hp hd hd1
  obtain ⟨F,A,hA⟩ := ht P δ hp hd hd1
  refine ⟨RQBins.exists_unique_bin hd,F,A,hA,?_,bin_count A hp hd hd1 hA.count hA.atScale
    (RQBins.card hp hd hd1)⟩
  intro ι q S g hb z hw h5
  exact receiveBin_rq A hA.all q S g RQBins.scale hb (RQBins.scale_lower hd hd1) z hw h5

/-- Accommodate an arbitrary fixed dyadic comparability factor in the
physical lengths. For the saved fine mesh one can take l = 2. The tag
bound on the right is expressed in the given coarse parameter δ. -/
theorem ordered_scaled (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a d v γ l : ℕ) (t β : ℝ) (Z : Agenda k)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters k, ∃ c : ℕ, T.rank = ChartSelection.normalRank hQE k a ha ∧ 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ P δ : ℝ, 2 ≤ P → 0 < δ → δ ≤ 1 →
        let ε := RQBins.scaled δ l
        (∀ R : Fin 3 → ℝ, (∀ i, δ/(2:ℝ)^l ≤ R i) → (∀ i, R i ≤ (2:ℝ)^l) →
          ∃! b : RQBins.Bin ε, ∀ i, RQBins.bigScale (δ:=δ) (l:=l) b i ≤ R i ∧
            R i < 2 * RQBins.bigScale (δ:=δ) (l:=l) b i) ∧
        ∃ F : Charts T r a P ε, ∃ A : Universal F (P^a),
          Result T Z r (m-1) a d v γ t β P ε F A ∧
          BinCounts (ρ:=RQBins.Bin ε) A P δ γ T.piecePower c ∧
          ∀ {ι : Type} (q : ι → RQBins.Bin ε) (S : RQBins.Bin ε → AugmentedState k)
            (g : ι → Gp), (∀ b, (S b).2 = (0, Matrix.diagonal (RQBins.bigScale (δ:=δ) (l:=l) b))) →
            ∀ z : ι, AugmentedTranslationStopped (P^a) (augmentedPullback (S (q z)) (g z)) →
              (P^a)⁻¹ ≤ augmentedOrbitSingularValues k (augmentedPullback (S (q z)) (g z)) 4 →
              ∃! u, receiveBin A q (fun w => input (S (q w)) (g w)) u z := by
  obtain ⟨_,T,hfix,hu,h1,h2,h3,h4,ht⟩ :=
    ordered_nets hCAD hCell hQE k m r a d v γ t β Z hm hr ha
  obtain ⟨y,hy⟩ := RQBins.scaled_log l
  refine ⟨T,(T.classPower+3)+y*(T.classPower+3),hfix,hu,h1,h2,h3,h4,?_⟩
  intro P δ hp hd hd1 ε
  have he := RQBins.scaled_positive hd l
  have he1 := RQBins.scaled_le_one hd1 l
  obtain ⟨_,F,A,hA,_,hbins⟩ := ht P ε hp he he1
  refine ⟨RQBins.exists_unique_bigBin (l:=l) hd,F,A,hA,
    hbins.enlarge hp hd hd1 he he1 (hy P δ hp hd hd1),?_⟩
  intro ι q S g hb z hw h5
  exact receiveBin_rq A hA.all q S g (RQBins.bigScale (δ:=δ) (l:=l)) hb
    (RQBins.bigScale_lower (l:=l) hd hd1) z hw h5

#print axioms ordered_nets
#print axioms ordered_scaled
end PaperI
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
namespace PaperII.CurveSection

theorem regular_assignment_fixed
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a d v γ l : ℕ) (t β : ℝ) (Z : Agenda k)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters k, ∃ c E : ℕ, T.rank = ChartSelection.normalRank hQE k a ha ∧ 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ P δ : ℝ, 2 ≤ P → 0 < δ → δ ≤ 1 →
      let ε := RQBins.scaled δ l
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a)),
        Result T Z r (m-1) a d v γ t β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P δ γ T.piecePower c ∧ OccupiedCutoff A P E ∧
        ∀ {ι : Type} (q : ι → RQBins.Bin ε) (g : ι → Gp) (Q : CoefficientSpace k),
          let S := fun i => FollowLabel.diagonalState (RQBins.bigScale (δ:=δ) (l:=l) i) Q
          ∀ z, AugmentedTranslationStopped P (augmentedPullback (S (q z)) (g z)) →
            (P^a)⁻¹ ≤ augmentedOrbitSingularValues k (augmentedPullback (S (q z)) (g z)) 4 →
            ∃! i, receiveBin A q (fun j => input (S (q j)) (g j)) i z := by
  obtain ⟨T,c,hfix,hwidth,h1,h2,h3,h4,hh⟩ :=
    ordered_scaled hCAD hCell hQE k m r a d v γ l t β Z hm hr ha
  obtain ⟨E,ho⟩ := occupied_cutoff hQE k hk T.grid T.chartPower
  refine ⟨T,c,E,hfix,hwidth,h1,h2,h3,h4,?_⟩
  intro P δ hP hd hd1
  obtain ⟨F,A,hresult,hcounts,hcover⟩ := (hh P δ hP hd hd1).2
  refine ⟨F,A,hresult,hcounts,ho (P:=P) hP hr hresult.prepared hresult.compare,?_⟩
  intro ι q g Q S z hs h5
  exact hcover q S g (fun _ => rfl) z (IncReg.stop_pow (by linarith) ha hs) h5

#print axioms regular_assignment_fixed
theorem catalogue_assignment_fixed
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a b v : ℕ) (t β : ℝ) (Z : Agenda k)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters k, ∃ c E : ℕ, T.rank = ChartSelection.normalRank hQE k a ha ∧ 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace k)) (sel : CoefficientSpace k → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (B : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T Z r (m-1) a b v 24 t β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        let Y := fun (Q : CoefficientSpace k) i => FollowLabel.diagonalState (ℓ i) Q
        let x := fun Q j => input (Y Q (q j)) (g j)
        (∀ Q i j, receiveBin A q (x Q) i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        ∀ Q ∈ S, ∀ j : ↥J, sel Q ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (Y Q (q j)) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues k (augmentedPullback (Y Q (q j)) (g j)) 4 →
            ∃! i, receiveBin A q (x Q) i j) := by
  obtain ⟨T,c,E,hfix,hw,h1,h2,h3,h4,hh⟩ :=
    regular_assignment_fixed hCAD hCell hQE k m r a b v 24 2 t β Z hk hm hr ha
  refine ⟨T,c,E,hfix,hw,h1,h2,h3,h4,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hθ hθ1 hprep
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 0
  obtain ⟨q,g,B,hf,hpack,hstop⟩ := hprep
  obtain ⟨F,A,hresult,hcounts,hcut,hcover⟩ := hh P (d.val 0) hP hd.1 hd.2.2
  refine ⟨F,A,q,g,B,hresult,hcounts,hf,hpack,?_⟩
  dsimp only
  constructor
  · intro Q i j h
    exact hcut (hf j) hθ hθ1 Q i.2 h.2
  · intro Q hQ j hj
    have hs := hstop Q hQ j hj
    exact ⟨hs,hcover q g Q j hs⟩

#print axioms catalogue_assignment_fixed
end PaperII.CurveSection
