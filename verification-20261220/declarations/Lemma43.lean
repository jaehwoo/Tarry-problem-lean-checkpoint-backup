import RegularPreparation
import BinCount
import RQBins
import RQScaled

/-! The printed lemma with the number m of prescribed samples, including
the anchor. Counts run over original indices in all dyadic RQ bins. -/
open Set RegularIntervalPreparation
noncomputable section
namespace PaperI
open GlobalChart RegularSectionDifferential OriginalNets
open scoped Classical

/-- The input is the fixed RQ representation of I443–467. In particular
rank is tested in this presentation. Every eligible label receives exactly
one tagged class, on the same partition used for fixed-label integration. -/
def AllOriginal {k r B : ℕ} {K M U L : ℝ}
    {F : ∀ b : Five k, Family b K M r B U} (A : Universal F L) (δ : ℝ) : Prop :=
  ∀ {ι : Type} (q : ι → RQBins.Bin δ) (S : RQBins.Bin δ → AugmentedState k)
    (g : ι → Gp), (∀ b, (S b).2 = (0, Matrix.diagonal (RQBins.scale b))) →
    ∀ z : ι, AugmentedTranslationStopped L (augmentedPullback (S (q z)) (g z)) →
      L⁻¹ ≤ augmentedOrbitSingularValues k (augmentedPullback (S (q z)) (g z)) 4 →
      ∃! l, receiveBin A q (fun w => input (S (q w)) (g w)) l z

/-- Regular decomposition and sampling nets, I1375–1396.
The estimates for sampled coefficients use the original normalized J.
The only published inputs are the three displayed real-algebraic contracts.
The degree is unrestricted and hence includes all k ≥ 2. -/
theorem regularPiecesAndFixedNets (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a d v γ : ℕ) (t β : ℝ) (Z : Agenda k)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    m - 1 + 1 = m ∧ ∃ T : Parameters k, 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ P δ : ℝ, 2 ≤ P → 0 < δ → δ ≤ 1 →
        (∀ R : Fin 3 → ℝ, (∀ i, δ ≤ R i) → (∀ i, R i ≤ 1) →
          ∃! b : RQBins.Bin δ, ∀ i, RQBins.scale b i ≤ R i ∧ R i < 2 * RQBins.scale b i) ∧
        ∃ F : Charts T r a P δ, ∃ A : Universal F (P^a),
          Result T Z r (m-1) a d v γ t β P δ F A ∧ AllOriginal A δ ∧
          BinCounts (ρ:=RQBins.Bin δ) A P δ γ T.piecePower (T.classPower+3) := by
  obtain ⟨T,hu,hrank,hgrid,hvol,hpool,ht⟩ :=
    regular_preparation hCAD hCell hQE k (m-1) r a d v γ t β Z hr ha
  refine ⟨Nat.sub_add_cancel hm,T,hu,hrank,hgrid,hvol,hpool,?_⟩
  intro P δ hp hd hd1
  obtain ⟨F,A,hA⟩ := ht P δ hp hd hd1
  refine ⟨RQBins.exists_unique_bin hd,F,A,hA,?_,bin_count A hp hd hd1 hA.count hA.atScale
    (RQBins.card hp hd hd1)⟩
  intro ι q S g hb z hw h5
  exact receiveBin_rq A hA.all q S g RQBins.scale hb (RQBins.scale_lower hd hd1) z hw h5

/-- Accommodate an arbitrary fixed dyadic comparability factor in the
physical lengths. For the saved fine mesh one can take l = 2. The tag
bound on the right is expressed in the given coarse parameter δ. -/
theorem regularPiecesAndFixedNets_scaled (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a d v γ l : ℕ) (t β : ℝ) (Z : Agenda k)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters k, ∃ c : ℕ, 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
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
  obtain ⟨_,T,hu,h1,h2,h3,h4,ht⟩ :=
    regularPiecesAndFixedNets hCAD hCell hQE k m r a d v γ t β Z hm hr ha
  obtain ⟨y,hy⟩ := RQBins.scaled_log l
  refine ⟨T,(T.classPower+3)+y*(T.classPower+3),hu,h1,h2,h3,h4,?_⟩
  intro P δ hp hd hd1 ε
  have he := RQBins.scaled_positive hd l
  have he1 := RQBins.scaled_le_one hd1 l
  obtain ⟨_,F,A,hA,_,hbins⟩ := ht P ε hp he he1
  refine ⟨RQBins.exists_unique_bigBin (l:=l) hd,F,A,hA,
    hbins.enlarge hp hd hd1 he he1 (hy P δ hp hd hd1),?_⟩
  intro ι q S g hb z hw h5
  exact receiveBin_rq A hA.all q S g (RQBins.bigScale (δ:=δ) (l:=l)) hb
    (RQBins.bigScale_lower (l:=l) hd hd1) z hw h5

#print axioms regularPiecesAndFixedNets
#print axioms regularPiecesAndFixedNets_scaled
end PaperI
