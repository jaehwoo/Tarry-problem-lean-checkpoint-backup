import HLAYExtract
import HLYSAssigned
import HLFResidual
import HLTEvent
import ARankCatalogue
import HLVLevels
import HLACut
import HLYTenReuse
import HLYDirect

/-! II1592–1633. The lower test is applied to the same corrected
representative as the reference in the signed path estimate. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.LYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_path (hres : Result T (jointAgenda 11) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 11) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 11) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : Gp) (σ : ℝ), PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
      (originalUpperCoefficientPullback S.1 z) ∧ σ*σ = 1 ∧
      (∀ i, |p i| ≤ P^n) ∧ p 2 = 0 ∧ p 4 = 1 ∧
      1 ≤ P^n * |p 1| ∧ margin 11 (P^T.rank)/4 ≤ |p 1| ∧
      |p 0| ≤ margin 11 (P^T.rank)/2 ∧ |p 3| ≤ 2*(P^d)⁻¹ ∧ |p 5| ≤ 2*(P^d)⁻¹ := by
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha⟩ := hs.toY.path_input ht hb4 hr hK hU hres.compare hB
  refine ⟨_,σ,hpath,ht.sign,ha,rfl,rfl,?_⟩
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  exact original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH
    hr hjet hn hu hs0

#print axioms assigned_path

open PaperII.LVChart (representative_pullback)
open PaperII.LFChart (chartPart)
open PaperI.FollowLabel
open scoped Classical
variable {κ ρ : Type}

theorem chart_path (hres : Result T (jointAgenda 11) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 11)}
    {sub : CoefficientSpace 11 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    {J : CoefficientSpace 11} (hz : J ∈ chartPart A q ℓ g S sub j e .Ty) :
    ∃ (p : Gp) (σ : ℝ), PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ (∀ i, |p i| ≤ P^n) ∧ p 2 = 0 ∧ p 4 = 1 ∧
      1 ≤ P^n * |p 1| ∧ margin 11 (P^T.rank)/4 ≤ |p 1| ∧
      |p 0| ≤ margin 11 (P^T.rank)/2 ∧ |p 3| ≤ 2*(P^d)⁻¹ ∧ |p 5| ≤ 2*(P^d)⁻¹ := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_path hres hP hnrm hcut hv z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms chart_path

end PaperII.LYChart.Swap
end

/-! II1592–1633. Use the fixed normal rank in the common
preparation. Original labels retain their multiplicity in the counts. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.LVChart
open scoped Classical
open PaperII.LFChart (envelope envelope_of_result residualBin original_grouping residual_count residual_scale)
namespace PaperII.LAChart

theorem agenda_catalogue (W : Agenda 11)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters 11, ∃ c E : ℕ, T.rank = ChartSelection.normalRank hQE 11 a ha ∧
      0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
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
        let Z := fun (Y : CoefficientSpace 11) i => FollowLabel.diagonalState (ℓ i) Y
        let x := fun Y j => input (Z Y (q j)) (g j)
        (∀ Y l j, receiveBin A q (x Y) l j →
          1 ≤ GlobalChart.length l.2 ∧ GlobalChart.length l.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (Z Y (q j)) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (Z Y (q j)) (g j)) 4 → ∃! l, receiveBin A q (x Y) l j)) := by
  obtain ⟨T,c,E,hfix,hw,h1,h2,h3,h4,hcat⟩ :=
    catalogue_assignment_fixed hCAD hCell hQE 11 m r a b v τ β W (by decide) hm hr ha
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
end PaperII.LAChart
end

/-! All levels of the ten-entry catalogue. The selected slots retain
the corrected numerator when projecting to the regular and ordinary
estimates. The significant-A contribution uses the sharp exponent 1139. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.LVChart
open PaperII.LFChart (chartPart short_event envelope residualBin)
open scoped Classical
namespace PaperII.LYChart.Swap
open PaperII.LAChart (choose_cutoff agenda_catalogue)
open PaperII.LFChart (choose_accuracy)

def OrdinaryLong (T : Parameters 11) (r a b v e₀ : ℕ) (SwapPart : SwapRule) : Prop :=
  ∃ s d n l : ℕ, ∀ {κ ρ : Type} {P δ τ β δ₁ : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      0 < δ₁ → δ₁ ≤ 1 → (2:ℝ)^e ≤ P^e₀/δ₁ →
      let Y := chartPart A q ℓ g S sub j e .Ty
      coefficientMeasure 11 Y ≤
        ENNReal.ofReal ((PaperII.Quartic.budget P δ₁)^s * ((2:ℝ)^e)^(-(1139:ℝ))) +
        coefficientMeasure 11 (SwapPart Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l))


theorem reduce_all (T : Parameters 11) (r a b v E s : ℕ) (SwapPart : SwapRule)
    (hlong : OrdinaryLong T r a b v E SwapPart) :
    ∃ z n l : ℕ, ∀ {κ ρ : Type} {P δ τ β d₁ d₂ : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A →
    0 < d₁ → d₁ ≤ 1 → d₁ ≤ d₂ →
    (∀ Y i k, PaperII.LVChart.assigned A q ℓ g Y i k → GlobalChart.length i.2 ≤ P^E/d₂) →
    let X := rqPart A q ℓ g S sub j e
    let Y := chartPart A q ℓ g S sub j e .Ty
    coefficientMeasure 11 X ≤ ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(1139:ℝ))) +
      coefficientMeasure 11 Y →
    coefficientMeasure 11 X ≤ ENNReal.ofReal ((PaperII.Quartic.budget P d₁)^z * ((2:ℝ)^e)^(-(1139:ℝ))) +
      coefficientMeasure 11 (SwapPart Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l)) := by
  obtain ⟨u,d,n,l,hu⟩ := hlong
  let z := max (max s u) ((a+1)*dimension 11 + d*1139)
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
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∃ T : Parameters 11, ∃ c E s n l : ℕ,
      T.rank = ChartSelection.normalRank hQE 11 a ha ∧ Reuse.SharpBound T r a b v ∧
      0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧ b ≤ v ∧
      (∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 11 (P^T.rank))^4 / 4096) ∧
      (∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ margin 11 (P^a) / 8) ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (B : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (jointAgenda 11) r (m-1) a b v 24 τ β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        (∀ (sub : CoefficientSpace 11 → ↥J → Prop) (j : ↥J) (e : ℕ),
          let V := chartPart A q ℓ g S sub j e
          coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((PaperII.Quartic.budget P (d.val 0))^s * ((2:ℝ)^e)^(-(1139:ℝ))) +
              coefficientMeasure 11 (SwapPart (V .Ty) ((2:ℝ)^e) (P^T.grid) (P^n) (P^l))) ∧
        let Z := fun (Y : CoefficientSpace 11) i => FollowLabel.diagonalState (ℓ i) Y
        let x := fun Y j => input (Z Y (q j)) (g j)
        (∀ Y l j, receiveBin A q (x Y) l j →
          1 ≤ GlobalChart.length l.2 ∧ GlobalChart.length l.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (Z Y (q j)) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (Z Y (q j)) (g j)) 4 → ∃! l, receiveBin A q (x Y) l j))

theorem ordinary_catalogue (hDTable : PaperII.LVChart.Table) (hTable : PaperII.LRChart.CorrectTable) (SwapPart : SwapRule)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hlong : ∀ (T : Parameters 11) (b v e₀ : ℕ),
      T.rank = normalRank hQE 11 a ha → 0 ≤ T.width →
      (∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 11 (P^T.rank))^4 / 4096) →
      b ≤ v → OrdinaryLong T r a b v e₀ SwapPart) :
    OrdinaryCatalogue SwapPart hQE m r a ha τ β := by
  obtain ⟨b₀,hcut⟩ := choose_cutoff (ChartSelection.normalRank hQE 11 a ha)
  obtain ⟨v₀,hacc⟩ := choose_accuracy a
  refine ⟨b₀,fun b hb => ⟨max v₀ b,?_⟩⟩
  intro v hv
  obtain ⟨hv₀,hbv⟩ := max_le_iff.mp hv
  obtain ⟨T,c,E,hfix,hw,h1,h2,h3,h4,hcat⟩ :=
    agenda_catalogue (jointAgenda 11) hCAD hCell hQE m r a b v τ β hm hr ha
  have hc : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 11 (P^T.rank))^4 / 4096 := by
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

end PaperII.LYChart.Swap
end

/-! II1592–1633. The sole remainder consists of
coefficients for which every available calibrated central reference
requires the interchange. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LFChart (chartPart)
open scoped Classical
namespace PaperII.LYChart.Swap
open Actual (Remainder direct_bound)

theorem ordinary_long (hTable : PaperII.LRChart.CorrectTable) (hQE : PublishedRealSemialgebraicity) (T : Parameters 11)
    (r a b v e₀ : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hfix : T.rank = normalRank hQE 11 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 11 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : OrdinaryLong T r a b v e₀ Remainder := by
  obtain ⟨n,hn,hs⟩ := direct_bound hTable T.grid (v+5*T.chartPower) e₀
  obtain ⟨s,hs'⟩ := hs (n*60) le_rfl
  let d := T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,n,n*60,?_⟩
  intro κ ρ P δ τ β δ₁ m F A q ℓ g S sub j e hP hres hH hd hd' he Y
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  have hnrm : ∀ Z : AugmentedState 11, AugmentedTranslationStopped (P^a) Z →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 Z 4 →
      AugmentedTranslationStopped (P^T.rank) Z ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 Z 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 Z 4 := by
    rw [hfix]
    exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 11 a ha)).2 P hP
  apply hs' hP (one_le_pow₀ (by norm_num)) hd hd' he
  intro J hJ
  obtain ⟨p,σ,hp',hσ,hup,_,_,hsig,_,_,_,h5⟩ :=
    chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ
  have hK : 1 ≤ P^T.rank := one_le_pow₀ hp
  have hsmall := margin_small 11 hK
  have ht := LAChart.terminal_accuracy (margin_pos 11 hK) hsmall
    (by positivity) (hcut P hP)
  obtain ⟨_,h1,_,h2,_⟩ := ht
  exact ⟨p,σ,hp',hσ,hup,hsig,by linarith only [h5,hsmall,h1,h2]⟩

#print axioms ordinary_long
end PaperII.LYChart.Swap
end
