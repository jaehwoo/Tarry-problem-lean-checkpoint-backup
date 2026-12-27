import SXYSJets

/-! Read the d, Tz and A estimates on the very same ten-entry
preparation. Project the estimates on the common slot. An equality
between the seven- and ten-entry agendas is neither needed nor true. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout


open PaperII.SVChart (DTrace selected_d_slot)
namespace PaperII.SYChart.Swap.Reuse
variable {r B : ℕ} {K M U L : ℝ} {b : Five 6}

private theorem d_jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 6)
    (i : F.Target) (l : (F.A i).Label) (x : Base 6) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 3) (hu : ‖u‖ ≤ 1/2) (hu' : u 3 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 6).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, DTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 6).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.SVChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.SVChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA.toD,hu',h0,hψ⟩

variable {F : ∀ b : Five 6, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with the projected jet estimates. -/
theorem actual_d_jet_slot_joint (A : Universal F L) (S : AugmentedState 6) (z : Gp)
    (b : Five 6) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 3) (hZ : (F b).agenda = jointAgenda 6)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, DTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.SVChart.OnJetSlot (F b) l (augmentedStateCoordinates 6 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_d_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 6).symm (augmentedStateCoordinates 6 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := d_jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms d_jets_of_owner
#print axioms actual_d_jet_slot_joint
private theorem f_jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 6)
    (i : F.Target) (l : (F.A i).Label) (x : Base 6) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 5) (hu : ‖u‖ ≤ 1/2) (hu' : u 5 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 6).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, PaperII.SFChart.FTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 6).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.SFChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.SFChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA.toF,hu',h0,hψ⟩

variable {F : ∀ b : Five 6, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with the projected jet estimates. -/
theorem actual_f_jet_slot (A : Universal F L) (S : AugmentedState 6) (z : Gp)
    (b : Five 6) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 5) (hZ : (F b).agenda = jointAgenda 6)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, PaperII.SFChart.FTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.SFChart.OnJetSlot (F b) l (augmentedStateCoordinates 6 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := PaperII.SFChart.selected_f_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 6).symm (augmentedStateCoordinates 6 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := f_jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms f_jets_of_owner
#print axioms actual_f_jet_slot

open PaperII.SAChart (ATrace selected_a_slot)
private theorem jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 6)
    (i : F.Target) (l : (F.A i).Label) (x : Base 6) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 0) (hu : ‖u‖ ≤ 1/2) (hu' : u 0 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 6).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 6).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.SAChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.SAChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA,hu',h0,hψ⟩

variable {F : ∀ b : Five 6, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with all thirteen jet estimates. -/
theorem actual_a_jet_slot (A : Universal F L) (S : AugmentedState 6) (z : Gp)
    (b : Five 6) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 0) (hZ : (F b).agenda = jointAgenda 6)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.SAChart.OnJetSlot (F b) l (augmentedStateCoordinates 6 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_a_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 6).symm (augmentedStateCoordinates 6 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms jets_of_owner
#print axioms actual_a_jet_slot
end PaperII.SYChart.Swap.Reuse

