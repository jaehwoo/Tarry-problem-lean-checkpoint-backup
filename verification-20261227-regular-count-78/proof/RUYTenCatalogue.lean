import RUTEvent
import ARankCatalogue
import RUVLevels
import RUACut
import RUYTenReuse
import RUYTenPath
import RUYDirect

/-! II1425–1562. Use the fixed normal rank in the common
preparation. Original labels retain their multiplicity in the counts. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.UVChart
open scoped Classical
open PaperII.UFChart (envelope envelope_of_result residualBin original_grouping residual_count residual_scale)
namespace PaperII.UAChart

theorem agenda_catalogue (W : Agenda 7)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters 7, ∃ c E : ℕ, T.rank = ChartSelection.normalRank hQE 7 a ha ∧
      0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 7)) (sel : CoefficientSpace 7 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (B : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T W r (m-1) a b v 24 τ β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        let Z := fun (Y : CoefficientSpace 7) i => FollowLabel.diagonalState (ℓ i) Y
        let x := fun Y j => input (Z Y (q j)) (g j)
        (∀ Y l j, receiveBin A q (x Y) l j →
          1 ≤ GlobalChart.length l.2 ∧ GlobalChart.length l.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (Z Y (q j)) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 7
            (augmentedPullback (Z Y (q j)) (g j)) 4 → ∃! l, receiveBin A q (x Y) l j)) := by
  obtain ⟨T,c,E,hfix,hw,h1,h2,h3,h4,hcat⟩ :=
    catalogue_assignment_fixed hCAD hCell hQE 7 m r a b v τ β W (by decide) hm hr ha
  refine ⟨T,c,E,hfix,hw,h1,h2,h3,h4,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep J ε ℓ
  obtain ⟨F,A,q,g,B,hres,hcnt,hf,hpack,hcut,hcov⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hθ hθ1 hprep
  refine ⟨F,A,q,g,B,hres,hcnt,hf,hpack,?_⟩
  intro Z x
  refine ⟨?_,hcov⟩
  intro Y l j hj
  refine ⟨?_,hcut Y l j hj⟩
  unfold GlobalChart.length
  cases level l.2 with
  | none => exact le_rfl
  | some e => exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

#print axioms agenda_catalogue
end PaperII.UAChart
end

/-! All levels of the ten-entry catalogue. The selected slots retain
the corrected numerator when projecting to the regular and ordinary
estimates. The significant-A contribution uses the sharp exponent 243. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.UVChart
open PaperII.UFChart (chartPart short_event envelope residualBin)
open scoped Classical
namespace PaperII.UYChart.Swap
open PaperII.UAChart (choose_cutoff agenda_catalogue)
open PaperII.UFChart (choose_accuracy)

def OrdinaryLong (T : Parameters 7) (r a b v e₀ : ℕ) (SwapPart : SwapRule) : Prop :=
  ∃ s d n l : ℕ, ∀ {κ ρ : Type} {P δ τ β δ₁ : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 7)) (sub : CoefficientSpace 7 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 7) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      0 < δ₁ → δ₁ ≤ 1 → (2:ℝ)^e ≤ P^e₀/δ₁ →
      let Y := chartPart A q ℓ g S sub j e .Ty
      coefficientMeasure 7 Y ≤
        ENNReal.ofReal ((PaperII.Quartic.budget P δ₁)^s * ((2:ℝ)^e)^(-(243:ℝ))) +
        coefficientMeasure 7 (SwapPart Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l))


theorem reduce_all (T : Parameters 7) (r a b v E s : ℕ) (SwapPart : SwapRule)
    (hlong : OrdinaryLong T r a b v E SwapPart) :
    ∃ z n l : ℕ, ∀ {κ ρ : Type} {P δ τ β d₁ d₂ : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 7)) (sub : CoefficientSpace 7 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 7) r m a b v 24 τ β P δ F A →
    0 < d₁ → d₁ ≤ 1 → d₁ ≤ d₂ →
    (∀ Y i k, PaperII.UVChart.assigned A q ℓ g Y i k → GlobalChart.length i.2 ≤ P^E/d₂) →
    let X := rqPart A q ℓ g S sub j e
    let Y := chartPart A q ℓ g S sub j e .Ty
    coefficientMeasure 7 X ≤ ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(243:ℝ))) +
      coefficientMeasure 7 Y →
    coefficientMeasure 7 X ≤ ENNReal.ofReal ((PaperII.Quartic.budget P d₁)^z * ((2:ℝ)^e)^(-(243:ℝ))) +
      coefficientMeasure 7 (SwapPart Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l)) := by
  obtain ⟨u,d,n,l,hu⟩ := hlong
  let z := max (max s u) ((a+1)*dimension 7 + d*243)
  refine ⟨z+1,n,l,?_⟩
  intro κ ρ P δ τ β d₁ d₂ m F A q ℓ g S sub j e hP hres hd hd' hle hcut X Y hx
  have hQ := budget_ge hP hd hd'
  have h1 : 1 ≤ PaperII.Quartic.budget P d₁ := by linarith
  have hH := one_le_pow₀ (n:=e) (show (1:ℝ) ≤ 2 by norm_num)
  by_cases hy : X.Nonempty
  · have hmax := level_cutoff hP hd hle hcut hy
    rcases le_total (P^d) ((2:ℝ)^e) with hl|hs
    · have hy' := hu q ℓ g S sub j e hP hres hl hd hd' hmax
      refine hx.trans ((add_le_add le_rfl hy').trans ?_)
      rw [← add_assoc]
      exact add_le_add (pay_two hP hQ hH (by unfold z; omega) (by unfold z; omega)) le_rfl
    · refine le_trans (short_event (A:=A) q ℓ g S sub j e d hP hs) (le_trans ?_ (le_add_of_nonneg_right (zero_le _)))
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (by linarith) hQ _).trans (pow_le_pow_right₀ h1 (by unfold z; omega))
  · rw [Set.not_nonempty_iff_eq_empty.mp hy,MeasureTheory.measure_empty]
    exact bot_le

#print axioms reduce_all


def OrdinaryCatalogue (SwapPart : SwapRule) (hQE : PublishedRealSemialgebraicity) (m r a : ℕ) (ha : 1 ≤ a) (τ β : ℝ) : Prop :=
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∃ T : Parameters 7, ∃ c E s n l : ℕ,
      T.rank = ChartSelection.normalRank hQE 7 a ha ∧ Reuse.SharpBound T r a b v ∧
      0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧ b ≤ v ∧
      (∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 7 (P^T.rank))^4 / 4096) ∧
      (∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ margin 7 (P^a) / 8) ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 7)) (sel : CoefficientSpace 7 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (B : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (jointAgenda 7) r (m-1) a b v 24 τ β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        (∀ (sub : CoefficientSpace 7 → ↥J → Prop) (j : ↥J) (e : ℕ),
          let V := chartPart A q ℓ g S sub j e
          coefficientMeasure 7 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((PaperII.Quartic.budget P (d.val 0))^s * ((2:ℝ)^e)^(-(243:ℝ))) +
              coefficientMeasure 7 (SwapPart (V .Ty) ((2:ℝ)^e) (P^T.grid) (P^n) (P^l))) ∧
        let Z := fun (Y : CoefficientSpace 7) i => FollowLabel.diagonalState (ℓ i) Y
        let x := fun Y j => input (Z Y (q j)) (g j)
        (∀ Y l j, receiveBin A q (x Y) l j →
          1 ≤ GlobalChart.length l.2 ∧ GlobalChart.length l.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (Z Y (q j)) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 7
            (augmentedPullback (Z Y (q j)) (g j)) 4 → ∃! l, receiveBin A q (x Y) l j))

theorem ordinary_catalogue (hDTable : PaperII.UVChart.Table) (hTable : PaperII.URChart.CorrectTable) (SwapPart : SwapRule)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hlong : ∀ (T : Parameters 7) (b v e₀ : ℕ),
      T.rank = normalRank hQE 7 a ha → 0 ≤ T.width →
      (∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 7 (P^T.rank))^4 / 4096) →
      b ≤ v → OrdinaryLong T r a b v e₀ SwapPart) :
    OrdinaryCatalogue SwapPart hQE m r a ha τ β := by
  obtain ⟨b₀,hcut⟩ := choose_cutoff (ChartSelection.normalRank hQE 7 a ha)
  obtain ⟨v₀,hacc⟩ := choose_accuracy a
  refine ⟨b₀,fun b hb => ⟨max v₀ b,?_⟩⟩
  intro v hv
  obtain ⟨hv₀,hbv⟩ := max_le_iff.mp hv
  obtain ⟨T,c,E,hfix,hw,h1,h2,h3,h4,hcat⟩ :=
    agenda_catalogue (jointAgenda 7) hCAD hCell hQE m r a b v τ β hm hr ha
  have hc : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 7 (P^T.rank))^4 / 4096 := by
    rw [hfix]
    exact hcut b hb
  have hsharp := Reuse.long_bound_sharp hTable hQE T r a b v hr ha hfix hw.le hc hbv
  obtain ⟨s,hs⟩ := Reuse.residual_levels hDTable hTable T hw.le r (m-1) a b v hr τ β h1 (hacc v hv₀)
    hsharp
  obtain ⟨z,n,l,hz⟩ := reduce_all T r a b v E s SwapPart (hlong T b v E hfix hw.le hc hbv)
  refine ⟨T,c,E,z,n,l,hfix,hsharp,hw,h1,h2,h3,h4,hbv,hc,hacc v hv₀,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep J ε ℓ
  obtain ⟨F,A,q,g,B,hres,hcnt,hf,hpack,hrest⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep
  refine ⟨F,A,q,g,B,hres,hcnt,hf,hpack,?_,hrest⟩
  intro sub j e V
  obtain ⟨hle,_,hd⟩ := coarseDyadicShapes_admissible L hL d.val d.property
  exact hz q ℓ g S sub j e hP hres (hd 0).1 (hd 0).2.2 hle
    (fun Y i k h => (hrest.1 Y i k h).2) (hs q ℓ g S sub j e hP hres)

#print axioms ordinary_catalogue

end PaperII.UYChart.Swap
end
