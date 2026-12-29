import HLARoster
import HLTJetSlot
import HLASlot
import HLVAllJets
import HLFBody
import HLAYRoster
import HLYSRoster

/-! II1592–1633. The assigned A section, the selected correction, all
six original and seven additional relative jet bounds, and the signed
trace refer to one and the same closed slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout

open PaperII.LVChart (ScaledSlot Rel rel_of_jet)
namespace PaperII.LAChart
section Gap
variable {k r B : ℕ} {K M U : ℝ} {b : Five k} {q : Fin 5 → ℝ}

structure AllJets (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base k) (r : ℕ) (U : ℝ) (e : ℕ) (I : Set ℝ) : Prop where
  rates : ∀ v : Fin 6, ∀ y ∈ I, ∀ l ≤ r, ∀ s ∈ I,
    |(A.F j).val h x (jet (observed (.inl v)) l) s| ≤
      (2*U/2^e)^l * (U * |(A.F j).val h x (observed (.inl v)) y|)
  joint : JointJets A j h x r U e I

theorem AllJets.toD {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {x : Base k} {e : ℕ} {I : Set ℝ} (H : AllJets A j h x r U e I) :
    PaperII.LVChart.AllJets A j h x r U e I := by
  refine ⟨H.rates,?_⟩
  intro v
  fin_cases v
  · exact H.joint 0
  · exact H.joint 1
  · exact H.joint 2

theorem AllJets.toF {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {x : Base k} {e : ℕ} {I : Set ℝ} (H : AllJets A j h x r U e I) :
    PaperII.LFChart.AllJets A j h x r U e I := by
  refine ⟨H.rates,?_⟩
  intro v
  fin_cases v
  · exact H.joint 0
  · exact H.joint 1
  · exact H.joint 2
  · exact H.joint 3
  · exact H.joint 4

#print axioms AllJets.toF
#print axioms AllJets.toD
private theorem rate_listed (Z : Agenda k) (r : ℕ) (v : Fin 6) :
    ∃ m, Z.table r m = observed (.inl v) := by
  let p : Z.Index r := (.inl (.inl v),0)
  refine ⟨Fintype.equivFin _ p,?_⟩
  rw [Agenda.table, Equiv.symm_apply_apply]
  rfl

/-- Compare the maximizing point of each original rate from SlotEstimate
with the requested point. The six rates and seven additional entries share U. -/
theorem all_jets_on_slot (S : Sheet b K M q) (j : Fin 6) (h : Fin (S.F j).C.count)
    (t : Fin ((S.T j h).n+1)) (x : Base k) {d₀ e₀ : ℕ}
    (hd : (S.F j).MatchesDegree h d₀ e₀ ((jointAgenda k).table r) (S.T j h))
    (hU : ClockBounds.width d₀ e₀ ≤ U) (d : Bool) (n e : ℕ) (a b' : ℝ)
    (hn : n < ((S.F j).arc h (S.T j h) t).stop d x)
    (ha : a ∈ Icc (((S.F j).arc h (S.T j h) t).lo d n x) (((S.F j).arc h (S.T j h) t).hi d n x))
    (hb : b' ∈ Icc (((S.F j).arc h (S.T j h) t).lo d n x) (((S.F j).arc h (S.T j h) t).hi d n x))
    (hab : a < b') (hm : ((S.F j).arc h (S.T j h) t).mass x a b' = (2:ℝ)^e)
    (hest : SlotEstimate S j h t x r U e (Icc a b')) :
    AllJets S j h x r U e (Icc a b') := by
  let F := S.F j
  let T := S.T j h
  let A := F.arc h T t
  refine ⟨?_,joint_relative F h T t x hd hU d n a b' _ hn ha hb hab (by positivity) hm⟩
  have hu : 0 < U := (ClockBounds.width_pos _ _).trans_le hU
  have active : x ∈ T.active t := by
    by_contra hx
    have gap := A.peeled_open hn
    change T.left t x < T.right t x at gap
    simp [Table.left,Table.right,indicator_of_not_mem hx] at gap
  have al : A.a x = T.u t.castSucc x := indicator_of_mem active _
  have ar : A.b x = T.u t.succ x := indicator_of_mem active _
  have hL : A.a x < a := (hest.gap (left_mem_Icc.mpr hab.le)).1
  have hR : b' < A.b x := (hest.gap (right_mem_Icc.mpr hab.le)).2
  have room := A.room d n x ha hb
  rw [al] at hL
  rw [ar] at hR
  rw [al,ar] at room
  intro v y hy l hl s hs
  obtain ⟨m,he⟩ := rate_listed (jointAgenda k) r v
  obtain ⟨z,hz,_,hj⟩ := hest.relative (.inl v)
  have cmp := F.degree_bounds h T _ hd x t a b' hab.le hL hR room.1 room.2 m (by
    intro u hu
    rw [he]
    have hg := hest.gap hu
    exact F.jet_domain h T t x u hg (observed (.inl v))
      ((F.basic_legal h T t x u hg).1 v) 0)
  rw [he] at cmp
  exact (hj l hl s hs).trans (mul_le_mul_of_nonneg_left
    ((cmp z hz y hy).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))) (by positivity))

theorem all_sample_gap (F : Family b K M r B U) (hZ : F.agenda = jointAgenda k)
    (hk : 1 ≤ K) (i : F.Target) (x : Base k) (z u : Gp)
    (hu : ‖u‖ ≤ 1/2)
    (j : Fin 6) (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n+1))
    (d : Bool) (n e m : ℕ)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈
      (F.A i).owner (⟨j,h,.inr (t,d)⟩,some (n,some e))) :
    ∃ p w, GlobalChart.Sampled F i x z j h t e m u p w ∧
      AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) := by
  let A := F.A i
  let v := originalUpperAffineComp z u
  let arc := (A.F j).arc h (A.T j h) t
  have hv : v = path (A.F j) h x (v j) := owner_value _ _ x v ho.2.1
  have ht : arc.takes d x (v j) (some (n,some e)) := ho.2.2.2
  obtain ⟨s,hs,hi⟩ := owner_interval arc d n e x (v j) ht
  obtain ⟨p,w,hp,hw,hord,hm,hest⟩ := actual_slot A (F.data i) j h t d n s e ⟨x,hs⟩
  have hz := hi p w hp hw
  refine ⟨p,w,⟨hu,hv,hz,hm,hest,choose_nodes_ordered arc x p w _ e m hz hest.gap hm,?_⟩,?_⟩
  · intro a ha ha'
    have he : originalUpperAffineComp z u = path (A.F j) h x (a 0) := by rw [ha]; exact hv
    exact interval_certificate A j h t x a z u hk (hu.trans (by norm_num)) he hest.gap hm ha'
  · obtain ⟨d₀,e₀,hU,hd⟩ := (F.data i).2 j h
    rw [hZ] at hd
    have hlt : min p w < max p w := by
      split at hord
      · exact (min_le_right p w).trans_lt (hord.trans_le (le_max_left p w))
      · exact (min_le_left p w).trans_lt (hord.trans_le (le_max_right p w))
    exact all_jets_on_slot A j h t x hd hU d n e _ _ hs.1
      ⟨le_min hp.1.1 hw.1.1,(min_le_left _ _).trans hp.1.2⟩
      ⟨hp.1.1.trans (le_max_left _ _),max_le hp.1.2 hw.1.2⟩ hlt hm hest

end Gap

section Assigned
variable {r B : ℕ} {K M U L : ℝ} {b : Five 11}

/-- The same inverse clock, owner, endpoints and rate bounds are used for
the whole trace. Expose ψ so later rescalings can refer to it directly. -/
def OnJetSlot (F : Family b K M r B U) (l : F.Labels) (x : Base 11) (z : Gp)
    (e m : ℕ) (σ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ) : Prop :=
  let i := l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let I := Icc 0 (((2:ℝ)^e)/2)
  ∃ t d n u p w, l.2.1.2.2 = .inr (t,d) ∧ l.2.2 = some (n,some e) ∧
    Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l.2 ∧
    GlobalChart.Sampled F i x z j h t e m u p w ∧
    AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) ∧ u 0 = 0 ∧ f 0 = u ∧
    ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
    ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧ f y 0 = σ*y

theorem OnJetSlot.onSlot {F : Family b K M r B U} {l : F.Labels} {x : Base 11} {z : Gp}
    {e m : ℕ} {σ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ} (h : OnJetSlot F l x z e m σ f ψ) :
    OnSlot F l x z e m σ f := by
  obtain ⟨t,d,n,u,p,w,ht,hl,ho,hc,_,hs⟩ := h
  exact ⟨t,d,n,u,p,w,ψ,ht,hl,ho,hc,hs⟩

theorem OnJetSlot.velocity {F : Family b K M r B U} {l : F.Labels} {x : Base 11}
    {z : Gp} {e m : ℕ} {σ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}
    (hs : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 0) {δ : ℝ} (hδ : 0 < δ)
    (hlen : δ*4 ≤ ((2:ℝ)^e)/2) :
    let i := l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    ∃ t d u p w, l.2.1.2.2 = .inr (t,d) ∧
      GlobalChart.Sampled F i x z j h t e m u p w ∧
      AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) ∧
      f 0 = u ∧ ψ 0 = originalUpperAffineComp z u j ∧
      ScaledSlot (F.A i) j h t x z (Icc (min p w) (max p w)) σ δ f ψ := by
  obtain ⟨t,d,_,u,p,w,ht,_,_,hc,hj,_,h0,hψ0,_,hψ⟩ := hs
  exact ⟨t,d,u,p,w,ht,hc,hj,h0,hψ0,rescale_signed F l.1 x _ _ t z u e m p w σ δ f ψ
    hb hδ hlen hc hψ⟩

private theorem jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 11)
    (i : F.Target) (l : (F.A i).Label) (x : Base 11) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 0) (hu : ‖u‖ ≤ 1/2) (hu' : u 0 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z) σ f ∧
      f 0 = u ∧ OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj,hu',h0,hψ⟩

variable {F : ∀ b : Five 11, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with all thirteen jet estimates. -/
theorem actual_a_jet_slot (A : Universal F L) (S : AugmentedState 11) (z : Gp)
    (b : Five 11) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 0) (hZ : (F b).agenda = jointAgenda 11)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, ATrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnJetSlot (F b) l (augmentedStateCoordinates 11 S) z e m σ f ψ ∧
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

end Assigned

#print axioms rate_listed
#print axioms all_jets_on_slot
#print axioms all_sample_gap
#print axioms OnJetSlot.onSlot
#print axioms OnJetSlot.velocity
#print axioms jets_of_owner
#print axioms actual_a_jet_slot
end PaperII.LAChart
end

/-! II1592–1633. The assigned Ty section, the selected correction, all
six original and nine additional relative jet bounds, and the signed
trace refer to one and the same closed slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout

open PaperII.LVChart (ScaledSlot Rel rel_of_jet)
namespace PaperII.LYChart
section Gap
variable {k r B : ℕ} {K M U : ℝ} {b : Five k} {q : Fin 5 → ℝ}

structure AllJets (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base k) (r : ℕ) (U : ℝ) (e : ℕ) (I : Set ℝ) : Prop where
  rates : ∀ v : Fin 6, ∀ y ∈ I, ∀ l ≤ r, ∀ s ∈ I,
    |(A.F j).val h x (jet (observed (.inl v)) l) s| ≤
      (2*U/2^e)^l * (U * |(A.F j).val h x (observed (.inl v)) y|)
  joint : JointJets A j h x r U e I

theorem AllJets.toA {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {x : Base k} {e : ℕ} {I : Set ℝ} (H : AllJets A j h x r U e I) :
    PaperII.LAChart.AllJets A j h x r U e I := by
  refine ⟨H.rates,?_⟩
  intro v
  fin_cases v
  · exact H.joint 0
  · exact H.joint 1
  · exact H.joint 2
  · exact H.joint 3
  · exact H.joint 4
  · exact H.joint 5
  · exact H.joint 6

#print axioms AllJets.toA
private theorem rate_listed (Z : Agenda k) (r : ℕ) (v : Fin 6) :
    ∃ m, Z.table r m = observed (.inl v) := by
  let p : Z.Index r := (.inl (.inl v),0)
  refine ⟨Fintype.equivFin _ p,?_⟩
  rw [Agenda.table, Equiv.symm_apply_apply]
  rfl

/-- Compare the maximizing point of each original rate from SlotEstimate
with the requested point. The six rates and nine additional entries share U. -/
theorem all_jets_on_slot (S : Sheet b K M q) (j : Fin 6) (h : Fin (S.F j).C.count)
    (t : Fin ((S.T j h).n+1)) (x : Base k) {d₀ e₀ : ℕ}
    (hd : (S.F j).MatchesDegree h d₀ e₀ ((jointAgenda k).table r) (S.T j h))
    (hU : ClockBounds.width d₀ e₀ ≤ U) (d : Bool) (n e : ℕ) (a b' : ℝ)
    (hn : n < ((S.F j).arc h (S.T j h) t).stop d x)
    (ha : a ∈ Icc (((S.F j).arc h (S.T j h) t).lo d n x) (((S.F j).arc h (S.T j h) t).hi d n x))
    (hb : b' ∈ Icc (((S.F j).arc h (S.T j h) t).lo d n x) (((S.F j).arc h (S.T j h) t).hi d n x))
    (hab : a < b') (hm : ((S.F j).arc h (S.T j h) t).mass x a b' = (2:ℝ)^e)
    (hest : SlotEstimate S j h t x r U e (Icc a b')) :
    AllJets S j h x r U e (Icc a b') := by
  let F := S.F j
  let T := S.T j h
  let A := F.arc h T t
  refine ⟨?_,joint_relative F h T t x hd hU d n a b' _ hn ha hb hab (by positivity) hm⟩
  have hu : 0 < U := (ClockBounds.width_pos _ _).trans_le hU
  have active : x ∈ T.active t := by
    by_contra hx
    have gap := A.peeled_open hn
    change T.left t x < T.right t x at gap
    simp [Table.left,Table.right,indicator_of_not_mem hx] at gap
  have al : A.a x = T.u t.castSucc x := indicator_of_mem active _
  have ar : A.b x = T.u t.succ x := indicator_of_mem active _
  have hL : A.a x < a := (hest.gap (left_mem_Icc.mpr hab.le)).1
  have hR : b' < A.b x := (hest.gap (right_mem_Icc.mpr hab.le)).2
  have room := A.room d n x ha hb
  rw [al] at hL
  rw [ar] at hR
  rw [al,ar] at room
  intro v y hy l hl s hs
  obtain ⟨m,he⟩ := rate_listed (jointAgenda k) r v
  obtain ⟨z,hz,_,hj⟩ := hest.relative (.inl v)
  have cmp := F.degree_bounds h T _ hd x t a b' hab.le hL hR room.1 room.2 m (by
    intro u hu
    rw [he]
    have hg := hest.gap hu
    exact F.jet_domain h T t x u hg (observed (.inl v))
      ((F.basic_legal h T t x u hg).1 v) 0)
  rw [he] at cmp
  exact (hj l hl s hs).trans (mul_le_mul_of_nonneg_left
    ((cmp z hz y hy).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))) (by positivity))

theorem all_sample_gap (F : Family b K M r B U) (hZ : F.agenda = jointAgenda k)
    (hk : 1 ≤ K) (i : F.Target) (x : Base k) (z u : Gp)
    (hu : ‖u‖ ≤ 1/2)
    (j : Fin 6) (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n+1))
    (d : Bool) (n e m : ℕ)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈
      (F.A i).owner (⟨j,h,.inr (t,d)⟩,some (n,some e))) :
    ∃ p w, GlobalChart.Sampled F i x z j h t e m u p w ∧
      AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) := by
  let A := F.A i
  let v := originalUpperAffineComp z u
  let arc := (A.F j).arc h (A.T j h) t
  have hv : v = path (A.F j) h x (v j) := owner_value _ _ x v ho.2.1
  have ht : arc.takes d x (v j) (some (n,some e)) := ho.2.2.2
  obtain ⟨s,hs,hi⟩ := owner_interval arc d n e x (v j) ht
  obtain ⟨p,w,hp,hw,hord,hm,hest⟩ := actual_slot A (F.data i) j h t d n s e ⟨x,hs⟩
  have hz := hi p w hp hw
  refine ⟨p,w,⟨hu,hv,hz,hm,hest,choose_nodes_ordered arc x p w _ e m hz hest.gap hm,?_⟩,?_⟩
  · intro a ha ha'
    have he : originalUpperAffineComp z u = path (A.F j) h x (a 0) := by rw [ha]; exact hv
    exact interval_certificate A j h t x a z u hk (hu.trans (by norm_num)) he hest.gap hm ha'
  · obtain ⟨d₀,e₀,hU,hd⟩ := (F.data i).2 j h
    rw [hZ] at hd
    have hlt : min p w < max p w := by
      split at hord
      · exact (min_le_right p w).trans_lt (hord.trans_le (le_max_left p w))
      · exact (min_le_left p w).trans_lt (hord.trans_le (le_max_right p w))
    exact all_jets_on_slot A j h t x hd hU d n e _ _ hs.1
      ⟨le_min hp.1.1 hw.1.1,(min_le_left _ _).trans hp.1.2⟩
      ⟨hp.1.1.trans (le_max_left _ _),max_le hp.1.2 hw.1.2⟩ hlt hm hest

end Gap

section Assigned
variable {r B : ℕ} {K M U L : ℝ} {b : Five 11}

/-- The same inverse clock, owner, endpoints and rate bounds are used for
the whole trace. Expose ψ so later rescalings can refer to it directly. -/
def OnJetSlot (F : Family b K M r B U) (l : F.Labels) (x : Base 11) (z : Gp)
    (e m : ℕ) (σ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ) : Prop :=
  let i := l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let I := Icc 0 (((2:ℝ)^e)/2)
  ∃ t d n u p w, l.2.1.2.2 = .inr (t,d) ∧ l.2.2 = some (n,some e) ∧
    Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l.2 ∧
    GlobalChart.Sampled F i x z j h t e m u p w ∧
    AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) ∧ u 4 = 0 ∧ f 0 = u ∧
    ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
    ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧
      bodyTime (F.A i) j h t x (ψ y) - bodyTime (F.A i) j h t x (ψ 0) = σ*y

theorem OnJetSlot.onSlot {F : Family b K M r B U} {l : F.Labels} {x : Base 11} {z : Gp}
    {e m : ℕ} {σ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ} (h : OnJetSlot F l x z e m σ f ψ) :
    OnSlot F l x z e m σ f := by
  obtain ⟨t,d,n,u,p,w,ht,hl,ho,hc,_,hs⟩ := h
  exact ⟨t,d,n,u,p,w,ψ,ht,hl,ho,hc,hs⟩

theorem OnJetSlot.velocity {F : Family b K M r B U} {l : F.Labels} {x : Base 11}
    {z : Gp} {e m : ℕ} {σ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}
    (hs : OnJetSlot F l x z e m σ f ψ) {δ : ℝ} (hδ : 0 < δ)
    (hlen : δ*4 ≤ ((2:ℝ)^e)/2) :
    let i := l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    ∃ t d u p w, l.2.1.2.2 = .inr (t,d) ∧
      GlobalChart.Sampled F i x z j h t e m u p w ∧
      AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) ∧
      f 0 = u ∧ ψ 0 = originalUpperAffineComp z u j ∧
      ScaledSlot (F.A i) j h t x z (Icc (min p w) (max p w)) σ δ f ψ := by
  obtain ⟨t,d,_,u,p,w,ht,_,_,hc,hj,_,h0,hψ0,_,hψ⟩ := hs
  exact ⟨t,d,u,p,w,ht,hc,hj,h0,hψ0,rescale_signed F l.1 x _ _ t z u e m p w σ δ f ψ
    hδ hlen hc hψ⟩

private theorem jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 11)
    (i : F.Target) (l : (F.A i).Label) (x : Base 11) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hu : ‖u‖ ≤ 1/2) (hu' : u 4 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, YTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z) σ f ∧
      f 0 = u ∧ OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := trace_of_sampled F i x j h t z u e m p w hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj,hu',h0,hψ⟩

variable {F : ∀ b : Five 11, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with all fifteen jet estimates. -/
theorem actual_y_jet_slot (A : Universal F L) (S : AugmentedState 11) (z : Gp)
    (b : Five 11) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 4) (hZ : (F b).agenda = jointAgenda 11)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, YTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnJetSlot (F b) l (augmentedStateCoordinates 11 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_y_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 11).symm (augmentedStateCoordinates 11 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := jets_of_owner (F b) hZ i l _ z u e m hK hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

end Assigned

#print axioms rate_listed
#print axioms all_jets_on_slot
#print axioms all_sample_gap
#print axioms OnJetSlot.onSlot
#print axioms OnJetSlot.velocity
#print axioms jets_of_owner
#print axioms actual_y_jet_slot
end PaperII.LYChart
end

/-! II1592–1633. The assigned Ty section, the selected correction, all
six original and ten additional relative jet bounds, and the signed
trace refer to one and the same closed slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout

open PaperII.LVChart (ScaledSlot Rel rel_of_jet)
namespace PaperII.LYChart.Swap
section Gap
variable {k r B : ℕ} {K M U : ℝ} {b : Five k} {q : Fin 5 → ℝ}

structure AllJets (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base k) (r : ℕ) (U : ℝ) (e : ℕ) (I : Set ℝ) : Prop where
  rates : ∀ v : Fin 6, ∀ y ∈ I, ∀ l ≤ r, ∀ s ∈ I,
    |(A.F j).val h x (jet (observed (.inl v)) l) s| ≤
      (2*U/2^e)^l * (U * |(A.F j).val h x (observed (.inl v)) y|)
  joint : JointJets A j h x r U e I

theorem AllJets.toY {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {x : Base k} {e : ℕ} {I : Set ℝ} (H : AllJets A j h x r U e I) :
    PaperII.LYChart.AllJets A j h x r U e I := by
  refine ⟨H.rates,?_⟩
  intro v
  fin_cases v
  · exact H.joint 0
  · exact H.joint 1
  · exact H.joint 2
  · exact H.joint 3
  · exact H.joint 4
  · exact H.joint 5
  · exact H.joint 6
  · exact H.joint 7
  · exact H.joint 8

#print axioms AllJets.toY
private theorem rate_listed (Z : Agenda k) (r : ℕ) (v : Fin 6) :
    ∃ m, Z.table r m = observed (.inl v) := by
  let p : Z.Index r := (.inl (.inl v),0)
  refine ⟨Fintype.equivFin _ p,?_⟩
  rw [Agenda.table, Equiv.symm_apply_apply]
  rfl

/-- Compare the maximizing point of each original rate from SlotEstimate
with the requested point. The six rates and ten additional entries share U. -/
theorem all_jets_on_slot (S : Sheet b K M q) (j : Fin 6) (h : Fin (S.F j).C.count)
    (t : Fin ((S.T j h).n+1)) (x : Base k) {d₀ e₀ : ℕ}
    (hd : (S.F j).MatchesDegree h d₀ e₀ ((jointAgenda k).table r) (S.T j h))
    (hU : ClockBounds.width d₀ e₀ ≤ U) (d : Bool) (n e : ℕ) (a b' : ℝ)
    (hn : n < ((S.F j).arc h (S.T j h) t).stop d x)
    (ha : a ∈ Icc (((S.F j).arc h (S.T j h) t).lo d n x) (((S.F j).arc h (S.T j h) t).hi d n x))
    (hb : b' ∈ Icc (((S.F j).arc h (S.T j h) t).lo d n x) (((S.F j).arc h (S.T j h) t).hi d n x))
    (hab : a < b') (hm : ((S.F j).arc h (S.T j h) t).mass x a b' = (2:ℝ)^e)
    (hest : SlotEstimate S j h t x r U e (Icc a b')) :
    AllJets S j h x r U e (Icc a b') := by
  let F := S.F j
  let T := S.T j h
  let A := F.arc h T t
  refine ⟨?_,joint_relative F h T t x hd hU d n a b' _ hn ha hb hab (by positivity) hm⟩
  have hu : 0 < U := (ClockBounds.width_pos _ _).trans_le hU
  have active : x ∈ T.active t := by
    by_contra hx
    have gap := A.peeled_open hn
    change T.left t x < T.right t x at gap
    simp [Table.left,Table.right,indicator_of_not_mem hx] at gap
  have al : A.a x = T.u t.castSucc x := indicator_of_mem active _
  have ar : A.b x = T.u t.succ x := indicator_of_mem active _
  have hL : A.a x < a := (hest.gap (left_mem_Icc.mpr hab.le)).1
  have hR : b' < A.b x := (hest.gap (right_mem_Icc.mpr hab.le)).2
  have room := A.room d n x ha hb
  rw [al] at hL
  rw [ar] at hR
  rw [al,ar] at room
  intro v y hy l hl s hs
  obtain ⟨m,he⟩ := rate_listed (jointAgenda k) r v
  obtain ⟨z,hz,_,hj⟩ := hest.relative (.inl v)
  have cmp := F.degree_bounds h T _ hd x t a b' hab.le hL hR room.1 room.2 m (by
    intro u hu
    rw [he]
    have hg := hest.gap hu
    exact F.jet_domain h T t x u hg (observed (.inl v))
      ((F.basic_legal h T t x u hg).1 v) 0)
  rw [he] at cmp
  exact (hj l hl s hs).trans (mul_le_mul_of_nonneg_left
    ((cmp z hz y hy).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))) (by positivity))

theorem all_sample_gap (F : Family b K M r B U) (hZ : F.agenda = jointAgenda k)
    (hk : 1 ≤ K) (i : F.Target) (x : Base k) (z u : Gp)
    (hu : ‖u‖ ≤ 1/2)
    (j : Fin 6) (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n+1))
    (d : Bool) (n e m : ℕ)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈
      (F.A i).owner (⟨j,h,.inr (t,d)⟩,some (n,some e))) :
    ∃ p w, GlobalChart.Sampled F i x z j h t e m u p w ∧
      AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) := by
  let A := F.A i
  let v := originalUpperAffineComp z u
  let arc := (A.F j).arc h (A.T j h) t
  have hv : v = path (A.F j) h x (v j) := owner_value _ _ x v ho.2.1
  have ht : arc.takes d x (v j) (some (n,some e)) := ho.2.2.2
  obtain ⟨s,hs,hi⟩ := owner_interval arc d n e x (v j) ht
  obtain ⟨p,w,hp,hw,hord,hm,hest⟩ := actual_slot A (F.data i) j h t d n s e ⟨x,hs⟩
  have hz := hi p w hp hw
  refine ⟨p,w,⟨hu,hv,hz,hm,hest,choose_nodes_ordered arc x p w _ e m hz hest.gap hm,?_⟩,?_⟩
  · intro a ha ha'
    have he : originalUpperAffineComp z u = path (A.F j) h x (a 0) := by rw [ha]; exact hv
    exact interval_certificate A j h t x a z u hk (hu.trans (by norm_num)) he hest.gap hm ha'
  · obtain ⟨d₀,e₀,hU,hd⟩ := (F.data i).2 j h
    rw [hZ] at hd
    have hlt : min p w < max p w := by
      split at hord
      · exact (min_le_right p w).trans_lt (hord.trans_le (le_max_left p w))
      · exact (min_le_left p w).trans_lt (hord.trans_le (le_max_right p w))
    exact all_jets_on_slot A j h t x hd hU d n e _ _ hs.1
      ⟨le_min hp.1.1 hw.1.1,(min_le_left _ _).trans hp.1.2⟩
      ⟨hp.1.1.trans (le_max_left _ _),max_le hp.1.2 hw.1.2⟩ hlt hm hest

end Gap

section Assigned
variable {r B : ℕ} {K M U L : ℝ} {b : Five 11}

/-- The same inverse clock, owner, endpoints and rate bounds are used for
the whole trace. Expose ψ so later rescalings can refer to it directly. -/
def OnJetSlot (F : Family b K M r B U) (l : F.Labels) (x : Base 11) (z : Gp)
    (e m : ℕ) (σ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ) : Prop :=
  let i := l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let I := Icc 0 (((2:ℝ)^e)/2)
  ∃ t d n u p w, l.2.1.2.2 = .inr (t,d) ∧ l.2.2 = some (n,some e) ∧
    Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l.2 ∧
    GlobalChart.Sampled F i x z j h t e m u p w ∧
    AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) ∧ u 4 = 0 ∧ f 0 = u ∧
    ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
    ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧
      bodyTime (F.A i) j h t x (ψ y) - bodyTime (F.A i) j h t x (ψ 0) = σ*y

theorem OnJetSlot.onSlot {F : Family b K M r B U} {l : F.Labels} {x : Base 11} {z : Gp}
    {e m : ℕ} {σ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ} (h : OnJetSlot F l x z e m σ f ψ) :
    OnSlot F l x z e m σ f := by
  obtain ⟨t,d,n,u,p,w,ht,hl,ho,hc,_,hs⟩ := h
  exact ⟨t,d,n,u,p,w,ψ,ht,hl,ho,hc,hs⟩

theorem OnJetSlot.velocity {F : Family b K M r B U} {l : F.Labels} {x : Base 11}
    {z : Gp} {e m : ℕ} {σ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}
    (hs : OnJetSlot F l x z e m σ f ψ) {δ : ℝ} (hδ : 0 < δ)
    (hlen : δ*4 ≤ ((2:ℝ)^e)/2) :
    let i := l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    ∃ t d u p w, l.2.1.2.2 = .inr (t,d) ∧
      GlobalChart.Sampled F i x z j h t e m u p w ∧
      AllJets (F.A i) j h x r U e (Icc (min p w) (max p w)) ∧
      f 0 = u ∧ ψ 0 = originalUpperAffineComp z u j ∧
      ScaledSlot (F.A i) j h t x z (Icc (min p w) (max p w)) σ δ f ψ := by
  obtain ⟨t,d,_,u,p,w,ht,_,_,hc,hj,_,h0,hψ0,_,hψ⟩ := hs
  exact ⟨t,d,u,p,w,ht,hc,hj,h0,hψ0,rescale_signed F l.1 x _ _ t z u e m p w σ δ f ψ
    hδ hlen hc hψ⟩

private theorem jets_of_owner (F : Family b K M r B U) (hZ : F.agenda = jointAgenda 11)
    (i : F.Target) (l : (F.A i).Label) (x : Base 11) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hu : ‖u‖ ≤ 1/2) (hu' : u 4 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z α| ≤ 2*K) :
    ∃ σ f ψ, YTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z) σ f ∧
      f 0 = u ∧ OnJetSlot F ⟨i,l⟩ x z e m σ f ψ := by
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
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := trace_of_sampled F i x j h t z u e m p w hc hf
    exact ⟨σ,f,ψ,ht,h0,t,d,n,u,p,w,rfl,rfl,ho,hc,hj,hu',h0,hψ⟩

variable {F : ∀ b : Five 11, Family b K M r B U}

/-- Reuse the selected correction in the assigned label. The endpoints
and the signed trace are chosen together with all sixteen jet estimates. -/
theorem actual_y_jet_slot (A : Universal F L) (S : AugmentedState 11) (z : Gp)
    (b : Five 11) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 4) (hZ : (F b).agenda = jointAgenda 11)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f ψ, YTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnJetSlot (F b) l (augmentedStateCoordinates 11 S) z e m σ f ψ ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  obtain ⟨σ₀,f₀,ht,hs,hu,hc,hn⟩ := selected_y_slot A S z b ⟨i,l⟩ e m hK hb hx he
  obtain ⟨_,_,_,u,_,_,_,_,_,ho,_,hu',h0,_⟩ := hs
  have hub : ‖u‖ ≤ 1/2 := h0 ▸ ht.initial
  have hf : ∀ α, |originalUpperCoefficientPullback
      ((augmentedStateCoordinates 11).symm (augmentedStateCoordinates 11 S)).1 z α| ≤ 2*K := by
    simpa only [LinearEquiv.symm_apply_apply] using ht.fixed
  obtain ⟨σ,f,ψ,ht',hf0,hj⟩ := jets_of_owner (F b) hZ i l _ z u e m hK hub hu' ho he hf
  have hv := hf0.trans h0.symm
  refine ⟨σ,f,ψ,?_,hj,hu,hv.trans hc,hv ▸ hn⟩
  simpa only [LinearEquiv.symm_apply_apply] using ht'

theorem OnJetSlot.toY {F : Family b K M r B U} {l : F.Labels} {x : Base 11}
    {z : Gp} {e m : ℕ} {σ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}
    (hs : OnJetSlot F l x z e m σ f ψ) :
    PaperII.LYChart.OnJetSlot F l x z e m σ f ψ := by
  obtain ⟨t,d,n,u,p,w,ht,hl,ho,hc,hj,hs'⟩ := hs
  exact ⟨t,d,n,u,p,w,ht,hl,ho,hc,hj.toY,hs'⟩

#print axioms OnJetSlot.toY
end Assigned

#print axioms rate_listed
#print axioms all_jets_on_slot
#print axioms all_sample_gap
#print axioms OnJetSlot.onSlot
#print axioms OnJetSlot.velocity
#print axioms jets_of_owner
#print axioms actual_y_jet_slot
end PaperII.LYChart.Swap
end
