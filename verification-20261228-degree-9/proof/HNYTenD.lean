import HNYSJets
import HNVAllocatedTail

/-! Read the d, Tz and A estimates on the very same ten-entry
preparation. Project the estimates on the common slot. An equality
between the seven- and ten-entry agendas is neither needed nor true. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout


open PaperII.NVChart (DTrace selected_d_slot)
namespace PaperII.NYChart.Swap.Reuse
variable {r B : ℕ} {K M U L : ℝ} {b : Five 9}

private theorem d_jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 9)
    (i : F.Target) (l : (F.A i).Label) (x : Base 9) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 3) (hu : ‖u‖ ≤ 1/2) (hu' : u 3 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 9).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, DTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 9).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.NVChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.NVChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA.toD,hu',h0,hψ⟩

variable {F : ∀ b : Five 9, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with the projected jet estimates. -/
theorem actual_d_jet_slot_joint (A : Universal F L) (S : AugmentedState 9) (z : Gp)
    (b : Five 9) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 3) (hZ : (F b).agenda = jointAgenda 9)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, DTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.NVChart.OnJetSlot (F b) l (augmentedStateCoordinates 9 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_d_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 9).symm (augmentedStateCoordinates 9 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := d_jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms d_jets_of_owner
#print axioms actual_d_jet_slot_joint
private theorem f_jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 9)
    (i : F.Target) (l : (F.A i).Label) (x : Base 9) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 5) (hu : ‖u‖ ≤ 1/2) (hu' : u 5 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 9).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, PaperII.NFChart.FTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 9).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.NFChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.NFChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA.toF,hu',h0,hψ⟩

variable {F : ∀ b : Five 9, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with the projected jet estimates. -/
theorem actual_f_jet_slot (A : Universal F L) (S : AugmentedState 9) (z : Gp)
    (b : Five 9) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 5) (hZ : (F b).agenda = jointAgenda 9)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, PaperII.NFChart.FTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.NFChart.OnJetSlot (F b) l (augmentedStateCoordinates 9 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := PaperII.NFChart.selected_f_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 9).symm (augmentedStateCoordinates 9 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := f_jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms f_jets_of_owner
#print axioms actual_f_jet_slot

open PaperII.NAChart (ATrace selected_a_slot)
private theorem jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 9)
    (i : F.Target) (l : (F.A i).Label) (x : Base 9) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 0) (hu : ‖u‖ ≤ 1/2) (hu' : u 0 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 9).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 9).symm x).1 z) σ f ∧
      f 0 = u ∧ PaperII.NAChart.OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := PaperII.NAChart.trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj.toY.toA,hu',h0,hψ⟩

variable {F : ∀ b : Five 9, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with all thirteen jet estimates. -/
theorem actual_a_jet_slot (A : Universal F L) (S : AugmentedState 9) (z : Gp)
    (b : Five 9) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 0) (hZ : (F b).agenda = jointAgenda 9)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      PaperII.NAChart.OnJetSlot (F b) l (augmentedStateCoordinates 9 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_a_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 9).symm (augmentedStateCoordinates 9 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := jets_of_owner (F b) hZ i l _ z u e m hK hb hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

#print axioms jets_of_owner
#print axioms actual_a_jet_slot
end PaperII.NYChart.Swap.Reuse
end

/-! Reuse the regular d and Tz estimates with the same ten-entry
preparation and the same assignment as the significant-A chart.
Each branch reads its own sublist of jets on the selected slot. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.NVChart
open scoped Classical
namespace PaperII.NYChart.Swap.Reuse
section Cover
variable {κ ρ : Type} {r : ℕ}

theorem joint_d_cover {k e E : ℕ} {P Q δ τ β : ℝ} {T : Parameters 9}
    {m a b v : ℕ} {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 9)} {sub : CoefficientSpace 9 → κ → Prop} {j : κ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hr : 1 ≤ r) (hU : 0 ≤ T.width)
    (hres : Result T (jointAgenda 9) r m a b v 24 τ β P δ F A)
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

theorem joint_d_tail (hDTable : PaperII.NVChart.Table) (T : Parameters 9) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 9)) (sub : CoefficientSpace 9 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (jointAgenda 9) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
      ∀ e : ℕ, coefficientMeasure 9 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(518:ℝ))) := by
  obtain ⟨k,hk⟩ := uniform_stability hDTable
  let n := needed k T.chartPower
  obtain ⟨β₀,hsh⟩ := left_to_sheets (n*24+2)
  obtain ⟨E₀,hvol⟩ := uniform_tail T.grid a (boxPower n) (n*24) 0 β₀ le_rfl
  let E := max (max E₀ (n*24)) ⌈1485*(diagPower n+2) + k⌉₊
  have hE : E₀ ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have he : n*24 ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK : 1485*(diagPower n+2) + k ≤ (E:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨7+E*51,?_⟩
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

end PaperII.NYChart.Swap.Reuse
end
