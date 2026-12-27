import RQAYSignificant
import RQYSAssigned

/-! I1631–1641, II1228–1273. The initial shear affects both the gauged β and
the left translation. Their contributions cancel in the original b slope. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.RFChart (firstRate firstRate_small)
namespace PaperII.RYChart

open PaperII.RAChart (terminal_accuracy)

private theorem slope_size {u b β τ δ z : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/4) (hb : 0 < b) (hcut : b ≤ u^4/4096)
    (hβ : u/2 ≤ |β|+b) (hτ : |τ| ≤ 1/u+2*b) (hδ : |δ| ≤ 2*b) (hz : |z| ≤ 1/2) :
    b ≤ |β+z*δ| ∧ u/4 ≤ |β+z*δ| ∧ |(z+τ)*δ| ≤ |β+z*δ|/2 := by
  obtain ⟨_,hm,hm',hb',_⟩ := terminal_accuracy hu hu' hb hcut
  have hbu : b ≤ u/8 := hb'.trans hm
  have hbu' : 32*b ≤ u^2 := by
    have h2 := pow_le_pow_left₀ (show 0 ≤ u^2/8 by positivity) hm 2
    nlinarith only [hm',h2,hb]
  have ht : |z+τ| * u ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hτ hu.le
    rw [add_mul,one_div,inv_mul_cancel₀ hu.ne'] at h
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hu.le).trans ?_
    nlinarith only [h,hbu,hu',hu,mul_le_mul_of_nonneg_right hbu hu.le,
      mul_le_mul_of_nonneg_right hz hu.le]
  have hp : |(z+τ)*δ| ≤ u/8 := by
    apply le_of_mul_le_mul_right _ hu
    rw [abs_mul]
    nlinarith only [mul_le_mul ht hδ (abs_nonneg δ) (by norm_num),hbu']
  have h := abs_sub (β+z*δ) (z*δ)
  rw [add_sub_cancel_right,abs_mul] at h
  have hQ : u/4 ≤ |β+z*δ| := by
    linarith only [h,hβ,hbu,mul_le_mul hz hδ (abs_nonneg _) (by norm_num)]
  exact ⟨by linarith only [hQ,hbu,hb],hQ,by linarith only [hp,hQ]⟩

private theorem slope_at_anchor {K b : ℝ} {S : AugmentedState 5} {w : Gp} {z : ℝ}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 5 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 5 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (ht : tyTests K b S)
    (hβ : margin 5 K/2 ≤ |fittedRates 4 S 1|)
    (hw : coordinateL2Norm (otherBodyRates 4 w - fittedRates 4 S) ≤ b)
    (hz : |z| ≤ 1/2) :
    let u := margin 5 K
    b ≤ |w 1+z*w 3| ∧ u/4 ≤ |w 1+z*w 3| ∧ |(z+w 2)*w 3| ≤ |w 1+z*w 3|/2 := by
  intro u
  have hc := fixed_thresholds 5 hK hb hb'
  have h6 := ht.1.1
  have hk := zero_lt_one.trans_le hK
  have hg : augmentedOrbitSingularValues 5 S 5 < augmentedOrbitSingularValues 5 S 4 :=
    ((h6.trans_le hc.eps_small).trans (by linarith only [inv_pos.mpr hk] :
      K⁻¹/4 < K⁻¹)).trans_le h5
  have hd := (inv_mul_lt_iff₀ hk).mp ((pivot_deletion S 3 h5).trans_lt ht.1.2)
  rcases near_cases S hK hstop hn h5 hc h6 hd with h|h
  · exact False.elim (ht.2.1 ((witness_iff hg).mpr h.1))
  have hu := margin_pos 5 hK
  have hm := margin_small 5 hK
  have hclose (i : Fin 5) : |otherBodyRates 4 w i - fittedRates 4 S i| ≤ b :=
    (SampleMinorVolume.abs_le_coordinateL2Norm
      (otherBodyRates 4 w - fittedRates 4 S) i).trans hw
  have up (i : Fin 5) : |otherBodyRates 4 w i| ≤ |fittedRates 4 S i| + b := by
    linarith only [abs_sub_abs_le_abs_sub (otherBodyRates 4 w i) (fittedRates 4 S i),hclose i]
  have hδ : |w 3| ≤ 2*b := (up 3).trans (by linarith only [ht.2.2.2.1])
  have hβ' : u/2 ≤ |otherBodyRates 4 w 1| + b := by
    have h1 := abs_sub_abs_le_abs_sub (fittedRates 4 S 1) (otherBodyRates 4 w 1)
    rw [abs_sub_comm] at h1
    linarith only [hβ,h1,hclose 1]
  have ht' : |otherBodyRates 4 w 2| ≤ 1/u+2*b := by
    have h2 : |weakest S 2 / weakest S 4 - fittedRates 4 S 2| ≤ b/2 :=
      (h.2.2.2.1 2).trans hc.err_tol
    have h3 := abs_sub_abs_le_abs_sub (fittedRates 4 S 2) (weakest S 2 / weakest S 4)
    rw [abs_sub_comm,abs_div] at h3
    have h4 : |weakest S 2| / |weakest S 4| ≤ 1/u :=
      div_le_div₀ (by norm_num) (weakest_bound S 2) hu h.2.1
    linarith only [up 2,h2,h3,h4,hb]
  exact slope_size hu hm hb hcut hβ' ht' hδ hz

variable {P δ τ β : ℝ} {T : Parameters 5} {Z : Agenda 5} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem primary_slope {z : ℝ} (hz : |z| ≤ 1/2)
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 5, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 5 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 5 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 5) (hb : b.1 = .Ty) (l : (F b).Labels) (x : Input 5)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let R := slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s
    let p := gaugeRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s
    let B := p 1+(z+R 2)*p 3
    1 ≤ P^n * |B| ∧ margin 5 (P^T.rank)/4 ≤ |B| ∧ |(z+R 2)*p 3| ≤ |B|/2 := by
  subst s
  intro R p B
  have hp : 1 ≤ P := by linarith
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.Ty,b.2) from Prod.ext hb rfl] at hel
  obtain ⟨hstop,hn',h5⟩ := hnrm _ hlegal.1.2.1 hlegal.1.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hfit⟩ := hres.anchor b l x hx e he
  specialize hfit hH
  change coordinateL2Norm (otherBodyRates b.1.index R - fittedRates b.1.index (current x)) ≤
    (P^v)⁻¹ at hfit
  rw [show b.1.index = 4 by rw [hb]; rfl] at hfit
  have hsmall := inv_anti₀ (show 0 < P^d by positivity) (pow_le_pow_right₀ hp hv)
  obtain ⟨hgood,hsizes⟩ := slope_at_anchor (w:=R) (one_le_pow₀ hp)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp)) hcut hstop hn' h5
    hel.1 hel.2.2 (hfit.trans hsmall) hz
  have hle := (inv_anti₀ (show 0 < P^v by positivity) (pow_le_pow_right₀ hp hn)).trans
    (hsmall.trans hgood)
  rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at hle
  have hB : B = R 1+z*R 3 := by
    change R 1-R 2*R 3+(z+R 2)*R 3 = _
    ring
  rw [hB]
  exact ⟨hle,hsizes⟩

#print axioms slope_size
#print axioms slope_at_anchor
#print axioms primary_slope
end PaperII.RYChart
end

/-! I1631–1641. The original b slope and all three signed suprema
are based on a single actual correction and its selected slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.RYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 5} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_b (hres : Result T (jointAgenda 5) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 5, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 5 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 5 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 5) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 5) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n) (hU₀ : 0 ≤ T.width) :
    let x := augmentedStateCoordinates 5 S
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
      let R := max 1 (gaugeSpan G j i x e I 0)
      let V := max 1 (gaugeSpan G j i x e I 3)
      let B := P^(n+T.chartPower)
      (1 ≤ P^n*|Q| ∧ margin 5 (P^T.rank)/4 ≤ |Q| ∧
        |a*gaugeRate G j i x (ψ 0) 3| ≤ |Q|/2) ∧
      ψ 0 ∈ I ∧ (∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ I) ∧
      (∀ y ∈ I, (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1|) ∧
      AllJets G j i x r T.width e I ∧
      exactSize G j i x e I ≤ 4*B^6*(V/H)*(1+R*V/H) ∧
      ∀ v : Fin 6, v = 0 ∨ v = 3 ∨ v = 5 →
        PaperII.DChart.Span (P^T.chartPower) ((2:ℝ)^e) (gaugeRate G j i x (ψ 0) v)
          (gaugeSpan G j i x e I v) := by
  intro x G j i
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hU : T.width ≤ P^T.chartPower := by
    linarith only [hres.compare.comparison,show 1 ≤ P^T.chartPower from one_le_pow₀ hp]
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  refine ⟨σ,f,ψ,ht,hs,?_⟩
  obtain ⟨t,_,_,u,p,w,_,_,_,hm,hj,_,h0,hψ0,_,hψ⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  have hz : |f 0 0| ≤ 1/2 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f 0) 0).trans ht.initial
  have hQ := primary_slope hz hres hP hnrm hcut hv b hb l (input S z) hx e he hH hn hu hs0
  have hlo : 1 ≤ P^n * |gaugeRate G j i x (ψ 0) 1| :=
    (original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH hr hjet hn hu hs0).1
  have hy := (hψ 0 ⟨le_rfl,by positivity⟩).1
  have hβ (y : ℝ) (h : y ∈ Icc (min p w) (max p w)) :
      (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1| := by
    rw [← one_div,div_le_iff₀ (by positivity),mul_comm,pow_add,mul_assoc]
    exact hlo.trans (mul_le_mul_of_nonneg_left
      ((hj.toY.gauge_bound _ hy _ h 1 (Or.inr (Or.inl rfl))).trans
      (mul_le_mul_of_nonneg_right hU (abs_nonneg _))) (by positivity))
  refine ⟨t,p,w,h0.symm ▸ hm,hQ,hy,fun y h => (hψ y h).1,hβ,hj,?_,?_⟩
  · have hpow : P^T.chartPower ≤ P^(n+T.chartPower) := pow_le_pow_right₀ hp (by omega)
    apply hj.displacement hm.2.2.2.2.1 hr (one_le_pow₀ hp) hU₀
      (hU.trans hpow) ⟨_,hy⟩ hK ((hres.compare.speed b).trans hpow)
    intro y h
    have h1 := hβ y h
    rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at h1
    exact h1
  · intro v hv'
    exact hj.toY.gauge_span hU _ hy v (hv'.imp_right Or.inr)

#print axioms assigned_b
end PaperII.RYChart.Swap
end
