import HLPieces

/-! II1595–1604 for k = 11. The two-sided length interval is taken on
the same assignment as the packing and count. One function of the
comparison factor K works for all prepared catalogues. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

def regularSet {κ ρ : Type} {r a : ℕ} {P δ : ℝ} {T : Parameters 11}
    {F : Charts T r a P δ} (A : Universal F (P^a)) (q : κ → ρ)
    (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp) (S : Set (CoefficientSpace 11))
    (sel : CoefficientSpace 11 → κ → Prop) (j : κ) (R K : ℝ) :
    Set (CoefficientSpace 11) :=
  {Y | Y ∈ S ∧ sel Y j ∧ ∃ i, assigned A q ℓ g Y i j ∧
    R / K ≤ GlobalChart.length i.2 ∧ GlobalChart.length i.2 ≤ K * R}

def ComparableRegular (m r a b v : ℕ) (τ β : ℝ) : Prop :=
  ∃ T : Parameters 11, ∃ l E : ℕ, ∃ C : ℝ → ℕ,
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (PaperII.LYChart.Swap.jointAgenda 11) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ j i, MeasurableSet {Y | assigned A q ℓ g Y i j}) ∧
        (∀ Y i, ((Finset.univ.filter (assigned A q ℓ g Y i)).card : ℝ) ≤
          P^T.piecePower * Λ * GlobalChart.length i.2) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ↔
            ∃! i, assigned A q ℓ g Y i j)) ∧
        ∀ (j : ↥J) (R K : ℝ), 1 ≤ R → 1 ≤ K →
          let sel₀ := fun Y (w : ↥J) => sel Y ⟨d,w.val⟩
          let phase := affineCoefficientMap 11 (c j) (B j)
          let lg₁ := 1+Real.log P+Real.log (d.val 0)⁻¹
          coefficientMeasure 11 (phase '' regularSet A q ℓ g S sel₀ j R K) ≤
            ENNReal.ofReal (P^(C K) * R^(-(1139:ℝ)) * lg₁^(C K))

theorem comparable_regular {m r a b v : ℕ} {τ β : ℝ}
    (h : PreparedRegular m r a b v τ β) : ComparableRegular m r a b v τ β := by
  obtain ⟨T,l,E,s,t,hcat⟩ := h
  have hex : ∀ K : ℝ, ∃ n : ℕ, K < (2:ℝ)^n :=
    fun K => pow_unbounded_of_one_lt K (by norm_num)
  choose w hw using hex
  refine ⟨T,l,E,fun K => fixedPower a s + w K * 1139 + 1,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel J ε ℓ c B
  obtain ⟨F,A,q,g,H,hR,hf,hpack,hcnt,hcut,hcov,hm,hcount,heq,htail⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel
  refine ⟨F,A,q,g,H,hR,hf,hpack,hcnt,hcut,hcov,hm,hcount,heq,?_⟩
  intro j R K hR' hK sel₀ phase lg₁
  apply le_trans _ ((htail j R hR').2.2 (w K))
  apply measure_mono
  apply Set.image_mono
  rintro Y ⟨hY,hs,i,hi,hlo,_⟩
  refine ⟨hY,hs,i,hi,?_⟩
  have hk := zero_lt_one.trans_le hK
  have hp : K ≤ P ^ w K :=
    (hw K).le.trans (pow_le_pow_left₀ (by norm_num) hP _)
  have hl := (div_le_iff₀ hk).mp hlo
  rw [mul_comm] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right hp
    ((div_nonneg (zero_le_one.trans hR') hk.le).trans hlo))

#print axioms comparable_regular
end PaperII.LVChart
end
