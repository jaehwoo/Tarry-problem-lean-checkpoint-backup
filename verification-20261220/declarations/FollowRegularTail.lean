import FollowLabelBounds
import FollowYAll
import FollowSchedule
import FollowAT

/-! Paper I, Theorem 4.1, I1348–1362. One measurable assignment with
the original packing count, a bounded-piece estimate, uniform fixed-label
decay without a logarithmic loss, and the printed estimate. No supplementary
long-arc, chart, rate, displacement, net or determinant premise. -/
open Set RegularIntervalPreparation
noncomputable section
namespace PaperI.SharpRegular
open SharpPath GlobalChart SharpUnion SharpRect OriginalNets RegularMargin RegularSectionDifferential
open scoped ENNReal
theorem regular_tail (cg : SharpDescent.PublishedComplexClebschGordan)
    (hermite : BalancedHermite.PublishedHermiteUniqueness) (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a γ l : ℕ) (t β : ℝ)
    (hk : 14 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    (chi k : ℝ) + 2 < beta k ∧
    ∃ d v : ℕ, ∃ T : Parameters k, ∃ c : ℕ, 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ P δ : ℝ, 2 ≤ P → 0 < δ → δ ≤ 1 →
        let ε := RQBins.scaled δ l
        (∀ R : Fin 3 → ℝ, (∀ i, δ/(2:ℝ)^l ≤ R i) → (∀ i, R i ≤ (2:ℝ)^l) →
          ∃! j : RQBins.Bin ε, ∀ i, RQBins.bigScale (δ:=δ) (l:=l) j i ≤ R i ∧
            R i < 2 * RQBins.bigScale (δ:=δ) (l:=l) j i) ∧
        ∃ F : Charts T r a P ε, ∃ A : Universal F (P^a),
          Result T (gaugeAgenda k) r (m-1) a d v γ t β P ε F A ∧
          BinCounts (ρ:=RQBins.Bin ε) A P δ γ T.piecePower c ∧
          FollowLabel.Bounds A P δ a D ∧
          (∀ z, coefficientMeasure k (atLevel A z (fun _ _ => True) none) ≤
            ENNReal.ofReal (P^((a+1)*dimension k))) ∧
          (∀ (z : Gp) (e : ℕ),
            coefficientMeasure k (atLevel A z (fun _ _ => True) (some e)) ≤
              ENNReal.ofReal (P^D * ((2:ℝ)^e)^(-beta k)) ∧
            coefficientMeasure k (atLevel A z (fun _ _ => True) (some e)) ≤
              target k P δ (2^e) D) ∧
          ∀ {ι : Type} (q : ι → RQBins.Bin ε) (S : RQBins.Bin ε → AugmentedState k)
            (g : ι → Gp), (∀ j, (S j).2 = (0, Matrix.diagonal (RQBins.bigScale (δ:=δ) (l:=l) j))) →
            ∀ z : ι, AugmentedTranslationStopped (P^a) (augmentedPullback (S (q z)) (g z)) →
              (P^a)⁻¹ ≤ augmentedOrbitSingularValues k (augmentedPullback (S (q z)) (g z)) 4 →
              ∃! y, receiveBin A q (fun i => input (S (q i)) (g i)) y z := by
  have hz := gauge_agenda k
  obtain ⟨n,han,hn⟩ := FollowSchedule.rank_exists hQE k a ha
  obtain ⟨N,hN⟩ := FollowEta.margin_power k n
  obtain ⟨v₀,hdf⟩ := FollowExt.df_tail cg hermite hk a (gaugeAgenda k) hz
  let d := 4*N+8
  let v := max v₀ d
  obtain ⟨T,c,heq,hu,h1,h2,h3,h4,ht⟩ :=
    FollowSchedule.regularPiecesAndFixedNets_scaled hCAD hCell hQE k m r a d v γ l t β
      (gaugeAgenda k) n han hn hm hr
  subst n
  obtain ⟨C,hC,df⟩ := hdf T h1
  obtain ⟨B,hB,ay⟩ := FollowExt.at_tail hermite hk T hn hN (FollowY.all_rates cg hermite hk)
  let D := max C B + 1
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(regular_threshold_margin k hk).2,d,v,T,c,hu,h1,h2,h3,h4,_,hD,?_⟩
  intro P δ hp hd hd1
  obtain ⟨hbin,F,A,hA,counts,allocation⟩ := ht P δ hp hd hd1
  have hb : ∀ z, coefficientMeasure k (atLevel A z (fun _ _ => True) none) ≤
      ENNReal.ofReal (P^((a+1)*dimension k)) := fun z => bounded hp A z _
  have hl : ∀ (z : Gp) (e : ℕ),
            coefficientMeasure k (atLevel A z (fun _ _ => True) (some e)) ≤
              ENNReal.ofReal (P^D * ((2:ℝ)^e)^(-beta k)) ∧
            coefficientMeasure k (atLevel A z (fun _ _ => True) (some e)) ≤
              target k P δ (2^e) D := by
    intro z e
    have decay := SharpNet.pair_bound hp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      (FollowExt.split_clocks A z e)
      (df hr hp (le_max_left _ _) hA z e)
      (ay hr hp hz le_rfl (le_max_right _ _) hA z e)
    exact ⟨decay,raise_bound hp hd hd1 (by positivity) hD decay⟩
  exact ⟨hbin,F,A,hA,counts,FollowLabel.bounds A hb hl,hb,hl,allocation⟩

#print axioms regular_tail
end PaperI.SharpRegular
