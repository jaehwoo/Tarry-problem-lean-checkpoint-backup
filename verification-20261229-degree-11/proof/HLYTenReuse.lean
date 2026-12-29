import HLAJetSlot
import HLVAllocatedTail
import HLTAssigned
import HLTUnion
import HLMarginCore
import HLFResidual
import HLAYExtract
import HLASharpRealized
import ARankCatalogue

/-! Read the d, Tz and A estimates on the very same ten-entry
preparation. Project the estimates on the common slot. An equality
between the seven- and ten-entry agendas is neither needed nor true. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout


open PaperII.LVChart (DTrace selected_d_slot)
namespace PaperII.LYChart.Swap.Reuse
variable {r B : ℕ} {K M U L : ℝ} {b : Five 11}

private theorem d_jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 11)
    (i : F.Target) (l : (F.A i).Label) (x : Base 11) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 3) (hu : ‖u‖ ≤ 1/2) (hu' : u 3 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, DTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.LVChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
  rcases l with ⟨⟨j,h,c⟩,code⟩
  rcases code with _ | ⟨n,_|y⟩
  · contradiction
  · contradiction
  · have hy : y = e := Option.some.inj he
    subst y
    rcases c with l|⟨t,d⟩
    · have hn : (some (n,some e) : ShellAssembly.Code) = none := ho.2.2.2
      contradiction
    obtain ⟨p,w,hc,hj⟩ := all_sample_gap F hZ hK i x z u hu j h t d n e m ho
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.LVChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA.toD,hu',h0,hψ⟩

variable {F : ∀ b : Five 11, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with the projected jet estimates. -/
theorem actual_d_jet_slot_joint (A : Universal F L) (S : AugmentedState 11) (z : Gp)
    (b : Five 11) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 3) (hZ : (F b).agenda = jointAgenda 11)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, DTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.LVChart.OnJetSlot (F b) l (augmentedStateCoordinates 11 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_d_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 11).symm (augmentedStateCoordinates 11 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := d_jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms d_jets_of_owner
#print axioms actual_d_jet_slot_joint
private theorem f_jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 11)
    (i : F.Target) (l : (F.A i).Label) (x : Base 11) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 5) (hu : ‖u‖ ≤ 1/2) (hu' : u 5 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, PaperII.LFChart.FTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.LFChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
  rcases l with ⟨⟨j,h,c⟩,code⟩
  rcases code with _ | ⟨n,_|y⟩
  · contradiction
  · contradiction
  · have hy : y = e := Option.some.inj he
    subst y
    rcases c with l|⟨t,d⟩
    · have hn : (some (n,some e) : ShellAssembly.Code) = none := ho.2.2.2
      contradiction
    obtain ⟨p,w,hc,hj⟩ := all_sample_gap F hZ hK i x z u hu j h t d n e m ho
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.LFChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA.toF,hu',h0,hψ⟩

variable {F : ∀ b : Five 11, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with the projected jet estimates. -/
theorem actual_f_jet_slot (A : Universal F L) (S : AugmentedState 11) (z : Gp)
    (b : Five 11) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 5) (hZ : (F b).agenda = jointAgenda 11)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, PaperII.LFChart.FTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.LFChart.OnJetSlot (F b) l (augmentedStateCoordinates 11 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := PaperII.LFChart.selected_f_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 11).symm (augmentedStateCoordinates 11 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := f_jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms f_jets_of_owner
#print axioms actual_f_jet_slot

open PaperII.LAChart (ATrace selected_a_slot)
private theorem jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 11)
    (i : F.Target) (l : (F.A i).Label) (x : Base 11) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 0) (hu : ‖u‖ ≤ 1/2) (hu' : u 0 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.LAChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
  rcases l with ⟨⟨j,h,c⟩,code⟩
  rcases code with _ | ⟨n,_|y⟩
  · contradiction
  · contradiction
  · have hy : y = e := Option.some.inj he
    subst y
    rcases c with l|⟨t,d⟩
    · have hn : (some (n,some e) : ShellAssembly.Code) = none := ho.2.2.2
      contradiction
    obtain ⟨p,w,hc,hj⟩ := all_sample_gap F hZ hK i x z u hu j h t d n e m ho
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.LAChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA,hu',h0,hψ⟩

variable {F : ∀ b : Five 11, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with all thirteen jet estimates. -/
theorem actual_a_jet_slot (A : Universal F L) (S : AugmentedState 11) (z : Gp)
    (b : Five 11) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 0) (hZ : (F b).agenda = jointAgenda 11)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.LAChart.OnJetSlot (F b) l (augmentedStateCoordinates 11 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_a_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 11).symm (augmentedStateCoordinates 11 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms jets_of_owner
#print axioms actual_a_jet_slot
end PaperII.LYChart.Swap.Reuse
end

/-! Reuse the regular d and Tz estimates with the same ten-entry
preparation and the same assignment as the significant-A chart.
Each branch reads its own sublist of jets on the selected slot. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart
open scoped Classical
namespace PaperII.LYChart.Swap.Reuse
section Cover
variable {κ ρ : Type} {r : ℕ}

theorem joint_d_cover {k e E : ℕ} {P Q δ τ β : ℝ} {T : Parameters 11}
    {m a b v : ℕ} {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 11)} {sub : CoefficientSpace 11 → κ → Prop} {j : κ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hr : 1 ≤ r) (hU : 0 ≤ T.width)
    (hres : Result T (jointAgenda 11) r m a b v 24 τ β P δ F A)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y)
    (hE : needed k T.chartPower * 24 ≤ E)
    (hH : P^(needed k T.chartPower * 24) ≤ (2:ℝ)^e) :
    let n := needed k T.chartPower
    LeftCover k T.grid (boxPower n) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  intro n
  rw [pow_mul] at hH
  have hn : k+13 ≤ n := le_max_left _ _
  have h8 : 8 ≤ P^n := calc
    _ ≤ P^3 := (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP _)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hu : |T.width| ≤ P^n :=
    (abs_of_nonneg hU).le.trans (significant_width hres.compare hP (le_max_right _ _))
  have hK : 1 ≤ P^T.grid := one_le_pow₀ (by linarith)
  have hst : LongPoints (P^T.grid) T.width (P^n) r e := actual_long_points hP hK hU hr hres.compare hH
  have hsel := selected_of_branch A q ℓ g S sub j e hd
  apply rates_to_cover hP hQ (one_le_pow₀ (by norm_num))
    (by omega : 1 ≤ n*24) hE (stepSize (P^n) ((2:ℝ)^e))
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨z,l,hz,hx,he⟩ := hsel Y hY
  obtain ⟨σ,f,ψ,ht,hs,_⟩ := actual_d_jet_slot_joint A
    (FollowLabel.diagonalState (ℓ (q j)) Y) (g j) z l e m hK hz (hres.roster z).1 hx he
  rw [representative_pullback] at ht
  exact ⟨σ,f,ht,hs.from_stop hz hr ht.sign hP rfl h8 hu hH hn hst⟩
end Cover

theorem joint_d_tail (hDTable : PaperII.LVChart.Table) (T : Parameters 11) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
      ∀ e : ℕ, coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(1139:ℝ))) := by
  obtain ⟨k,hk⟩ := uniform_stability hDTable
  let n := needed k T.chartPower
  obtain ⟨β₀,hsh⟩ := left_to_sheets (n*24+2)
  obtain ⟨E₀,hvol⟩ := uniform_tail T.grid a (boxPower n) (n*24) 0 β₀ le_rfl
  let E := max (max E₀ (n*24)) ⌈3003*(diagPower n+2) + k⌉₊
  have hE : E₀ ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have he : n*24 ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK : 3003*(diagPower n+2) + k ≤ (E:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨7+E*181,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres hd e
  refine hvol E hE P Q hP hQ A (ℓ (q j)) (g j) e _ ?_ ?_
  · rintro _ ⟨Y,hY,rfl⟩
    have hm := hY.2.2
    rw [FollowLabel.phase_eq] at hm
    exact hm
  · intro hH
    have ha : 0 ≤ diagPower n + 2 := by unfold diagPower; positivity
    exact hsh hk hP hQ ha hK (by positivity) le_rfl
      (joint_d_cover hP hQ hr hU hres hd he hH.le)

#print axioms joint_d_cover
#print axioms joint_d_tail

end PaperII.LYChart.Swap.Reuse
end

/-! Reuse the regular d and Tz estimates with the same ten-entry
preparation and the same assignment as the significant-A chart.
Each branch reads its own sublist of jets on the selected slot. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart
open scoped Classical
namespace PaperII.LYChart.Swap.Reuse
section Tz
open Set RegularIntervalPreparation
open PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection
open PaperII.LFChart (chartPart)

variable {P δ τ β : ℝ} {T : Parameters 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem joint_tz_assigned (hres : Result T (jointAgenda 11) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ ChartSelection.margin 11 (P^a) / 8)
    (b : Five 11) (hb : b.1 = .Tz) (l : (F b).Labels) (S : AugmentedState 11) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v+T.chartPower ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : PaperII.FChart.RefRates) (σ : ℝ), PaperII.LFChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
      (originalUpperCoefficientPullback S.1 z) ∧ σ*σ = 1 ∧
      |p.a| ≤ P^n ∧ |p.c| ≤ P^n ∧ |p.d| ≤ P^n ∧
      (1 ≤ P^n*|p.a| ∨ 1 ≤ P^n*|p.c|) := by
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb5 : b.1.index = 5 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_f_jet_slot A S z b l e m hK hb5
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha,hc,hd⟩ := hs.path_input ht hb5 hr hK hU hres.compare hB
  refine ⟨_,σ,hpath,ht.sign,ha,hc,hd,?_⟩
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  exact (PaperII.LFChart.original_significant hres hP hrank hacc b hb l (input S z) hx e he hH
    hr hjet hn hu hs0).1

#print axioms joint_tz_assigned

end Tz

open PaperII.LFChart (chartPart split_positive_level short_event realized_bound_of_margins)
section Event

variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 11} {r m a b v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem joint_tz_chart (hres : Result T (jointAgenda 11) r m a b v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ ChartSelection.margin 11 (P^a) / 8)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v+T.chartPower ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 11)}
    {sub : CoefficientSpace 11 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    {J : CoefficientSpace 11} (hz : J ∈ chartPart A q ℓ g S sub j e .Tz) :
    ∃ (p : PaperII.FChart.RefRates) (σ : ℝ), PaperII.LFChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ |p.a| ≤ P^n ∧ |p.c| ≤ P^n ∧ |p.d| ≤ P^n ∧
      (1 ≤ P^n*|p.a| ∨ 1 ≤ P^n*|p.c|) := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := joint_tz_assigned hres hP hrank hacc z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms joint_tz_chart

end Event

open MeasureTheory

theorem adjoin_d (hDTable : PaperII.LVChart.Table) (T : Parameters 11) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A →
      ∀ (e : ℕ) (M : ENNReal), let V := chartPart A q ℓ g S sub j e
        coefficientMeasure 11 (V .Tz) ≤ M →
        coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
          ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(1139:ℝ))) + M +
            coefficientMeasure 11 (V .A) + coefficientMeasure 11 (V .Ty) := by
  obtain ⟨s,ht⟩ := joint_d_tail hDTable T hU r m a b v hr τ β
  refine ⟨s,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres e M V hm
  have hd : coefficientMeasure 11 (V .D) ≤
      ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(1139:ℝ))) := by
    unfold V chartPart
    refine (ht q ℓ g S _ j hP hQ hres ?_ e).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)) (pow_nonneg (by linarith : 0 ≤ Q) s)))
    rintro Y _ ⟨_,z,hz,hx⟩
    exact ⟨z,by rw [hz]; rfl,hx⟩
  rw [split_positive_level A q ℓ g S sub j e]
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  exact (measure_union_le _ _).trans (add_le_add hd hm)

#print axioms adjoin_d


def TzLongBound (T : Parameters 11) (r a v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m b : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 11 (chartPart A q ℓ g S sub j e .Tz) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(1139:ℝ)))

theorem joint_tz_long (hTable : PaperII.LRChart.CorrectTable) (T : Parameters 11) (r a v : ℕ)
    (hr : 1 ≤ r) (hrank : a ≤ T.rank) (hU : 0 ≤ T.width)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 11 (P^a) / 8) :
    TzLongBound T r a v := by
  obtain ⟨n,s,hn,hs⟩ := realized_bound_of_margins hTable (LRChart.all_margins hTable) T.grid (v+5*T.chartPower)
  let d := n + T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,?_⟩
  intro κ ρ P δ τ β m b F A q ℓ g S sub j e hP hres hH
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hn' : v+T.chartPower ≤ n := by omega
  have hn'' : 5*T.chartPower ≤ n := by omega
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  apply hs hP (hpow n (by unfold d; omega))
  intro J hJ
  exact joint_tz_chart hres hP hrank (hacc P hP) hr hU hn' hn'' hl hj hJ

#print axioms joint_tz_long

private theorem combined_loss {P H : ℝ} {s t n : ℕ}
    (hp : 2 ≤ P) (hh : 1 ≤ H) (hs : s ≤ n) (ht : t ≤ n) :
    ENNReal.ofReal (P^s * H^(-(1139:ℝ))) + ENNReal.ofReal (P^t * H^(-(1139:ℝ))) ≤
      ENNReal.ofReal (P^(n+1) * H^(-(1139:ℝ))) := by
  have hp1 : 1 ≤ P := by linarith
  have hz := Real.rpow_le_rpow_of_exponent_le hh (le_refl (-(1139:ℝ)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P^s * H^(-(1139:ℝ)) + P^t * H^(-(1139:ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (P^s + P^t) * H^(-(1139:ℝ)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [pow_le_pow_right₀ hp1 hs,pow_le_pow_right₀ hp1 ht,
          mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ P^n)]) (by positivity)

theorem combined_levels (hDTable : PaperII.LVChart.Table) (hTable : PaperII.LRChart.CorrectTable) (T : Parameters 11) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) (hrank : a ≤ T.rank)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 11 (P^a) / 8) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ),
      2 ≤ P → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A →
      let V := chartPart A q ℓ g S sub j e
      coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(1139:ℝ))) +
          coefficientMeasure 11 (V .A) + coefficientMeasure 11 (V .Ty) := by
  obtain ⟨t,d,hz⟩ := joint_tz_long hTable T r a v hr hrank hU hacc
  obtain ⟨s,hd⟩ := adjoin_d hDTable T hU r m a b v hr τ β
  let n := max (max s t) ((a+1)*dimension 11+d*1139)
  refine ⟨n+1,?_⟩
  intro κ ρ P δ F A q ℓ g S sub j e hP hres V
  rcases le_total ((2:ℝ)^e) (P^d) with hshort|hl
  · refine (short_event (A:=A) q ℓ g S sub j e d hP hshort).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
      (by unfold n; omega)) (by positivity)
  · have h := hd q ℓ g S sub j hP le_rfl hres e _ (hz q ℓ g S sub j e hP hres hl)
    refine h.trans (add_le_add_right (add_le_add_right ?_ _) _)
    exact combined_loss hP (one_le_pow₀ (by norm_num))
      (by unfold n; omega) (by unfold n; omega)

#print axioms combined_loss
#print axioms combined_levels
end PaperII.LYChart.Swap.Reuse

end

/-! II1592–1633. The lower test is applied to the same corrected
representative as the reference in the signed path estimate. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.LYChart.Swap.Reuse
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
    (b : Five 11) (hb : b.1 = .A) (l : (F b).Labels) (S : AugmentedState 11) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : PaperII.LAChart.RefRates) (σ : ℝ), PaperII.LAChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
      (originalUpperCoefficientPullback S.1 z) ∧ σ*σ = 1 ∧
      |p.d| ≤ P^n ∧ |p.e| ≤ P^n ∧ |p.f| ≤ P^n ∧
      1 ≤ P^n*|p.e| := by
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb0 : b.1.index = 0 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_a_jet_slot A S z b l e m hK hb0
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha,hc,hd⟩ := hs.path_input ht hb0 hr hK hU hres.compare hB
  refine ⟨_,σ,hpath,ht.sign,ha,hc,hd,?_⟩
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  exact PaperII.LAChart.original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH
    hr hjet hn hu hs0

#print axioms assigned_path
end PaperII.LYChart.Swap.Reuse

/-! The original RQ event with the enlarged list of prepared entries.
Uniqueness identifies the mode supplied by chart membership with the
mode of the assigned piece at the specified level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart (representative_pullback)
open PaperII.LFChart (chartPart)
open RegularIntervalPreparation PaperI.FollowLabel
open scoped Classical
namespace PaperII.LYChart.Swap.Reuse

variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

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
    {J : CoefficientSpace 11} (hz : J ∈ chartPart A q ℓ g S sub j e .A) :
    ∃ (p : PaperII.LAChart.RefRates) (σ : ℝ), PaperII.LAChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ |p.d| ≤ P^n ∧ |p.e| ≤ P^n ∧ |p.f| ≤ P^n ∧
      1 ≤ P^n*|p.e| := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_path hres hP hnrm hcut hv z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms chart_path

end PaperII.LYChart.Swap.Reuse

end

/-! Use the original significant-A paths from the extended roster,
without changing the assignment used for Ty. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.LVChart
open PaperII.LFChart (chartPart)
open scoped Classical
namespace PaperII.LYChart.Swap.Reuse

def SharpBound (T : Parameters 11) (r a b v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 11 (chartPart A q ℓ g S sub j e .A) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(1139:ℝ)))

theorem long_bound_sharp (hTable : PaperII.LRChart.CorrectTable) (hQE : PublishedRealSemialgebraicity) (T : Parameters 11)
    (r a b v : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a) (hfix : T.rank = normalRank hQE 11 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 11 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : SharpBound T r a b v := by
  obtain ⟨n,s,hn,hs⟩ := PaperII.LAChart.sharp_realized hTable T.grid (v+5*T.chartPower)
  let d := n + T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,?_⟩
  intro κ ρ P δ τ β m F A q ℓ g S sub j e hP hres hH
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  have hnrm : ∀ Y : AugmentedState 11, AugmentedTranslationStopped (P^a) Y →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 Y 4 →
      AugmentedTranslationStopped (P^T.rank) Y ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 Y 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 Y 4 := by
    rw [hfix]
    exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 11 a ha)).2 P hP
  apply hs hP (hpow n (by unfold d; omega))
  intro J hJ
  exact chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ

#print axioms long_bound_sharp
end PaperII.LYChart.Swap.Reuse

end

/-! II1592–1633, II1592–1633 on the extended ten-entry agenda. The long A estimate consumes its own level
threshold. For shorter levels, use the original event bound. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart (rqPart)
open PaperII.LFChart (chartPart short_event)
namespace PaperII.LYChart.Swap.Reuse

private theorem combined_A_loss {P H : ℝ} {s t n : ℕ}
    (hp : 2 ≤ P) (hh : 1 ≤ H) (hs : s ≤ n) (ht : t ≤ n) :
    ENNReal.ofReal (P^s * H^(-(1139:ℝ))) + ENNReal.ofReal (P^t * H^(-(1139:ℝ))) ≤
      ENNReal.ofReal (P^(n+1) * H^(-(1139:ℝ))) := by
  have hp1 : 1 ≤ P := by linarith
  have hz := Real.rpow_le_rpow_of_exponent_le hh (by norm_num : -(1139:ℝ) ≤ -1139)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P^s * H^(-(1139:ℝ)) + P^t * H^(-(1139:ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (P^s + P^t) * H^(-(1139:ℝ)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [pow_le_pow_right₀ hp1 hs,pow_le_pow_right₀ hp1 ht,
          mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ P^n)]) (by positivity)

theorem residual_levels (hDTable : PaperII.LVChart.Table) (hTable : PaperII.LRChart.CorrectTable) (T : Parameters 11) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) (hrank : a ≤ T.rank)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 11 (P^a) / 8)
    (hlong : SharpBound T r a b v) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ),
      2 ≤ P → Result T (jointAgenda 11) r m a b v 24 τ β P δ F A →
      let V := chartPart A q ℓ g S sub j e
      coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(1139:ℝ))) +
          coefficientMeasure 11 (V .Ty) := by
  obtain ⟨t,d,hz⟩ := hlong
  obtain ⟨s,hd⟩ := combined_levels hDTable hTable T hU r m a b v hr τ β hrank hacc
  let n := max (max s t) ((a+1)*dimension 11+d*1139)
  refine ⟨n+1,?_⟩
  intro κ ρ P δ F A q ℓ g S sub j e hP hres V
  rcases le_total ((2:ℝ)^e) (P^d) with hshort|hl
  · refine (short_event (A:=A) q ℓ g S sub j e d hP hshort).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
      (by unfold n; omega)) (by positivity)
  · refine (hd q ℓ g S sub j e hP hres).trans (add_le_add_right ?_ _)
    refine (add_le_add (le_refl _) (hz q ℓ g S sub j e hP hres hl)).trans ?_
    exact combined_A_loss hP (one_le_pow₀ (by norm_num))
      (by unfold n; omega) (by unfold n; omega)

#print axioms combined_A_loss
#print axioms residual_levels
end PaperII.LYChart.Swap.Reuse

end
end
