import YBRelative

/-! I1631. The original relative b grid with its own initial shear.
The separate absolute grid in YBGrid is used for the common slice net. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.YChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 4} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_relative (hres : Result T (jointAgenda 4) r m a d v γ τ β P δ F A)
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
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r) (hn : v ≤ n) (hU₀ : 0 ≤ T.width) :
    let x := augmentedStateCoordinates 4 S
    let G := (F b).A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    ∃ σ f ψ, YTrace (P^T.grid) ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnJetSlot (F b) l x z e m σ f ψ ∧
      ∃ t p w, GlobalChart.Sampled (F b) l.1 x z j i t e m (f 0) p w ∧
      let a := slotRate G j i x (ψ 0) 2
      let Q := gaugeRate G j i x (ψ 0) 1+a*gaugeRate G j i x (ψ 0) 3
      let I := Icc (min p w) (max p w)
      let H := (2:ℝ)^e
      let W := max 1 (gaugeSpan G j i x e I 5)
      let R := max 1 (gaugeSpan G j i x e I 0)
      let V := max 1 (gaugeSpan G j i x e I 3)
      ∀ L ρ ε q : ℝ, (P^T.chartPower)^5 ≤ L → 8 ≤ L → R*V ≤ H*ρ →
        0 < ε → ε ≤ 1 → 0 < q → 8*P^n*(1+T.width^2+P^n*ρ) ≤ ε/2^24*q →
        ∃ s : ℝ, ∃ Y : ℕ → ℝ, 0 < s ∧ s*4 ≤ H/2 ∧
          8*|σ*s| *T.width^2 ≤ ε/2^24*H ∧ σ*s*Q = σ*GridSign Q*(H/q) ∧
          TimeGrid ε Y ∧
          ∀ k : ℕ, k ≤ 3 →
            originalUpperRelativeFrame (f 0) (f (s*Y k)) 1 = σ*GridSign Q*(H/q)*k ∧
            Inside H R V W (4*(512*L)^2) (originalUpperRelativeFrame (f 0) (f (s*Y k))) := by
  intro x G j i
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hU : T.width ≤ P^T.chartPower := by
    linarith only [hres.compare.comparison,show 1 ≤ P^T.chartPower from one_le_pow₀ hp]
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  refine ⟨σ,f,ψ,ht,hs,?_⟩
  have hs' := hs
  obtain ⟨t,_,_,u,p,w,_,_,_,hm,hj,_,h0,hψ0,_,hψ⟩ := hs'
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  have hQ := primary_slope (z:=0) (by norm_num) hres hP hnrm hcut hv b hb l (input S z)
    hx e he hH hn hu hs0
  simp only [zero_add] at hQ
  have hi := (hψ 0 ⟨le_rfl,by positivity⟩).1
  have hspan (v : Fin 6) (h : v = 0 ∨ v = 3 ∨ v = 5) :=
    hj.toY.gauge_span hU _ hi v (h.imp_right Or.inr)
  refine ⟨t,p,w,h0.symm ▸ hm,?_⟩
  intro a₀ Q I H W R V L ρ ε q hL h8 hρ hε h1 hq hshort
  have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
  have ha := (hspan 0 (Or.inl rfl)).lo.trans (le_max_right 1 _)
  have hd := (hspan 3 (Or.inr (Or.inl rfl))).lo.trans (le_max_right 1 _)
  have hf := (hspan 5 (Or.inr (Or.inr rfl))).lo.trans (le_max_right 1 _)
  obtain ⟨s,hs₀,h4,hsmall,hshort',heq⟩ := b_spacing hσ (one_le_pow₀ (by norm_num))
    (one_le_pow₀ hp) hQ.1 (by positivity) (by linarith only [h1]) hq ha hd hρ hshort
  have hnz := abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hQ.1) (by positivity))
  have hnz' := abs_pos.mp (show 0 < |σ*s| by rw [abs_mul,hσ,one_mul,abs_of_pos hs₀];exact hs₀)
  obtain ⟨Y,hY,hgrid⟩ := hs.relative_b_levels hb4 hr hs₀ h4 hnz' hε h1
    (by positivity) le_rfl hsmall hnz hQ.2.2 hshort'
  obtain ⟨hportion,hbound⟩ := hs.portion ht hb4 hr hK hU₀ hres.compare hL hs₀ h4 hsmall
  have hω : |σ*s| ≤ (2:ℝ)^e := by
    rw [abs_mul,hσ,one_mul,abs_of_pos hs₀]
    linarith
  obtain ⟨g,r,l',_,_,hg⟩ := hportion.boxes (by linarith) (one_le_pow₀ (by norm_num))
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (by linarith only [h1])
    hω ha (hbound 1) hd hf
  exact ⟨s,Y,hs₀,h4,hsmall,heq,hY,fun k hk => ⟨(hgrid k hk).trans
    (congrArg (fun d : ℝ => d * k) heq),(hg _ (hY.2 k hk).1).2.2.1⟩⟩

#print axioms assigned_relative
end PaperII.YChart.Swap
