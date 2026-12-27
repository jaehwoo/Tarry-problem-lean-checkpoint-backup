import AYSignificant

/-! II975–980. Propagate the central lower bound from the actual
anchor to its entire selected slot and compare all three suprema there. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.YChart
variable {P δ τ β : ℝ} {T : Parameters 4} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_full_slot (hres : Result T (jointAgenda 4) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 4, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 4 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 4 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 4 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 4) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 4) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n) :
    let x := augmentedStateCoordinates 4 S
    let G := (F b).A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    ∃ σ f ψ, OnJetSlot (F b) l x z e m σ f ψ ∧
      ∃ t p w, GlobalChart.Sampled (F b) l.1 x z j i t e m (f 0) p w ∧
      let I := Icc (min p w) (max p w)
      ψ 0 ∈ I ∧ (∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ I) ∧
      (∀ y ∈ I, (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1|) ∧
      ∀ v : Fin 6, v = 0 ∨ v = 3 ∨ v = 5 →
        PaperII.DChart.Span (P^T.chartPower) ((2:ℝ)^e) (gaugeRate G j i x (ψ 0) v)
          (gaugeSpan G j i x e I v) := by
  intro x G j i
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hU : T.width ≤ P^T.chartPower := by
    linarith only [hres.compare.comparison,show 1 ≤ P^T.chartPower from one_le_pow₀ hp]
  obtain ⟨σ,f,ψ,_,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  refine ⟨σ,f,ψ,hs,?_⟩
  obtain ⟨t,_,_,u,p,w,_,_,_,hm,hj,_,h0,hψ0,_,hψ⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  have hlo : 1 ≤ P^n * |gaugeRate G j i x (ψ 0) 1| :=
    (original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH hr hjet hn hu hs0).1
  have hy := (hψ 0 ⟨le_rfl,by positivity⟩).1
  refine ⟨t,p,w,h0.symm ▸ hm,hy,fun y h => (hψ y h).1,?_,?_⟩
  · intro y h
    rw [← one_div,div_le_iff₀ (by positivity),mul_comm,pow_add,mul_assoc]
    exact hlo.trans (mul_le_mul_of_nonneg_left
      ((hj.gauge_bound _ hy _ h 1 (Or.inr (Or.inl rfl))).trans
      (mul_le_mul_of_nonneg_right hU (abs_nonneg _))) (by positivity))
  · intro v hv'
    exact hj.gauge_span hU _ hy v (hv'.imp_right Or.inr)

#print axioms assigned_full_slot
end PaperII.YChart
