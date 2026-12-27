import YBSpacing
import YBSamples

/-! I1631–1641. The original b slope and all three signed suprema
are based on a single actual correction and its selected slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.YChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 4} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_grid (hres : Result T (jointAgenda 4) r m a d v γ τ β P δ F A)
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
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n) (hU₀ : 0 ≤ T.width) :
    let x := augmentedStateCoordinates 4 S
    let G := (F b).A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    ∃ σ f ψ, YTrace (P^T.grid) ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnJetSlot (F b) l x z e m σ f ψ ∧
      ∃ t p w, GlobalChart.Sampled (F b) l.1 x z j i t e m (f 0) p w ∧
      let a := f 0 0+slotRate G j i x (ψ 0) 2
      let Q := gaugeRate G j i x (ψ 0) 1+a*gaugeRate G j i x (ψ 0) 3
      let I := Icc (min p w) (max p w)
      let H := (2:ℝ)^e
      let W := max 1 (gaugeSpan G j i x e I 5)
      let R := max 1 (gaugeSpan G j i x e I 0)
      let V := max 1 (gaugeSpan G j i x e I 3)
      let B := P^(n+T.chartPower)
      (1 ≤ P^n*|Q| ∧ margin 4 (P^T.rank)/4 ≤ |Q| ∧
        |a*gaugeRate G j i x (ψ 0) 3| ≤ |Q|/2) ∧
      ψ 0 ∈ I ∧ (∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ I) ∧
      (∀ y ∈ I, (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1|) ∧
      AllJets G j i x r T.width e I ∧
      exactSize G j i x e I ≤ 4*B^6*(V/H)*(1+R*V/H) ∧
      ∀ L ρ ε q : ℝ, (P^T.chartPower)^5 ≤ L → 8 ≤ L → R*V ≤ H*ρ →
        0 < ε → ε ≤ 1 → 0 < q → 8*P^n*(1+T.width^2+P^n*ρ) ≤ ε/2^24*q →
        ∃ s : ℝ, ∃ Y : ℕ → ℝ, 0 < s ∧ s*4 ≤ H/2 ∧
          8*|σ*s| *T.width^2 ≤ ε/2^24*H ∧ σ*s*Q = σ*GridSign Q*(H/q) ∧
          TimeGrid ε Y ∧ (∀ k : ℕ, k ≤ 3 → f (s*Y k) 1 = f 0 1+σ*GridSign Q*(H/q)*k) ∧
          let h := picked .Md f s Y
          Window (P^T.grid) (originalUpperCoefficientPullback S.1 z) h ∧ h 0 = 0 ∧
          ∀ j : Fin 3, Inside H R V W (L^10) (h j.succ) ∧
            |h j.succ 1-σ*GridSign Q*(H/q)*((j.val:ℝ)+1)| ≤ 1/2 := by
  intro x G j i
  obtain ⟨σ,f,ψ,ht,hs,t,p,w,hm,hQ,hi,hy,hl,hj,hu,hspan⟩ :=
    assigned_b hres hP hnrm hcut hv b hb l S z hx e he hH hr hjet hn hU₀
  refine ⟨σ,f,ψ,ht,hs,t,p,w,hm,hQ,hi,hy,hl,hj,hu,?_⟩
  intro L ρ ε q hL h8 hρ hε h1 hq hshort
  have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
  have hpb : 1 ≤ P := by linarith
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have ha := (hspan 0 (Or.inl rfl)).lo.trans (le_max_right 1 _)
  have hd := (hspan 3 (Or.inr (Or.inl rfl))).lo.trans (le_max_right 1 _)
  have hf := (hspan 5 (Or.inr (Or.inr rfl))).lo.trans (le_max_right 1 _)
  obtain ⟨s,hs₀,h4,hsmall,hshort',heq⟩ := b_spacing hσ (one_le_pow₀ (by norm_num))
    (one_le_pow₀ hpb) hQ.1 (by positivity) (by linarith only [h1]) hq ha hd hρ hshort
  have hnz := abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hQ.1) (by positivity))
  obtain ⟨Y,hY,hgrid,hwin,h0,hbox⟩ := hs.b_samples ht hb4 hr (one_le_pow₀ hpb) hU₀
    hres.compare hL h8 (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    hs₀ h4 hε h1 (by positivity) le_rfl hsmall ha hd hf hnz hQ.2.2 hshort'
  rw [heq] at hgrid hbox
  exact ⟨s,Y,hs₀,h4,hsmall,heq,hY,hgrid,hwin,h0,hbox⟩

#print axioms assigned_grid
end PaperII.YChart.Swap
