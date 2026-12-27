import RQAPivot
import RQAYExtract
import RQTSignificant

/-! I1596–1598 and II1228–1273. At the assigned anchor, the central rate survives
the τδ correction. The constants use the same rank and terminal cutoff. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.RFChart (firstRate firstRate_small)
namespace PaperII.RYChart

open PaperII.RAChart (terminal_accuracy)

private theorem central_size {u b β τ δ : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/4) (hb : 0 < b) (hcut : b ≤ u^4/4096)
    (hβ : u/2 ≤ |β|+b) (hτ : |τ| ≤ 1/u+2*b) (hδ : |δ| ≤ 2*b) :
    u/4 ≤ |β-τ*δ| := by
  obtain ⟨_,hm,hm',hb',_⟩ := terminal_accuracy hu hu' hb hcut
  have hbu : b ≤ u/8 := hb'.trans hm
  have hbu' : 32*b ≤ u^2 := by
    have h2 := pow_le_pow_left₀ (show 0 ≤ u^2/8 by positivity) hm 2
    nlinarith only [hm',h2,hb]
  have ht : |τ| * u ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hτ hu.le
    rw [add_mul,one_div,inv_mul_cancel₀ hu.ne'] at h
    nlinarith only [h,hbu,hu',hu,mul_le_mul_of_nonneg_right hbu hu.le]
  have hp : |τ*δ| ≤ u/8 := by
    apply le_of_mul_le_mul_right _ hu
    rw [abs_mul]
    nlinarith only [mul_le_mul ht hδ (abs_nonneg δ) (by norm_num),hbu']
  have h := abs_add_le (β-τ*δ) (τ*δ)
  rw [sub_add_cancel] at h
  linarith only [h,hp,hβ,hbu]

theorem central_at_anchor {K b : ℝ} {S : AugmentedState 5} {w j : Gp}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 5 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 5 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (ht : tyTests K b S) (ha : |fittedRates 4 S 0| < margin 5 K/4)
    (hβ : margin 5 K/2 ≤ |fittedRates 4 S 1|)
    (hw : coordinateL2Norm (otherBodyRates 4 w - fittedRates 4 S) ≤ b)
    (hj : |j 2| ≤ b) :
    let u := margin 5 K
    let r := yRate w j
    b ≤ |r 1| ∧ u/4 ≤ |r 1| ∧ |r 0| ≤ u/2 ∧ |r 3| ≤ 2*b ∧ |r 5| ≤ 2*b := by
  intro u r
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
  have hγ : |w 5| ≤ 2*b := (up 4).trans (by linarith only [ht.2.2.2.2.1])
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
  have hgood : u/4 ≤ |r 1| := central_size hu hm hb hcut hβ' ht' hδ
  have hbu : b ≤ u/8 := by
    obtain ⟨_,h₁,_,h₂,_⟩ := terminal_accuracy hu hm hb hcut
    exact h₂.trans h₁
  have hα : |w 0| ≤ u/4+b := (up 0).trans (add_le_add ha.le le_rfl)
  exact ⟨(by linarith only [hbu,hgood,hb]),hgood,
    (abs_add_le (w 0) (j 2)).trans (by linarith only [hα,hj,hbu]),hδ,hγ⟩

variable {P δ τ β : ℝ} {T : Parameters 5} {Z : Agenda 5} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem original_significant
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
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let w := yRate (slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
      (firstRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
    1 ≤ P^n * |w 1| ∧ margin 5 (P^T.rank)/4 ≤ |w 1| ∧
      |w 0| ≤ margin 5 (P^T.rank)/2 ∧ |w 3| ≤ 2*(P^d)⁻¹ ∧ |w 5| ≤ 2*(P^d)⁻¹ := by
  subst s
  intro w
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.Ty,b.2) from Prod.ext hb rfl] at hel
  obtain ⟨hstop,hn',h5⟩ := hnrm _ hlegal.1.2.1 hlegal.1.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hslot,hfit⟩ := hres.anchor b l x hx e he
  have hest := hslot.2.2.2.2.1
  have hy := hslot.2.2.1
  have hj := firstRate_small hres.compare hest hK hP hr hjet _ hy 2
  specialize hfit hH
  let j := l.2.1.1
  let i := l.2.1.2.1
  let u := correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val
  let y := originalUpperAffineComp x.2 u j
  let R := slotRate ((F b).A l.1) j i x.1 y
  let R' := firstRate ((F b).A l.1) j i x.1 y
  change coordinateL2Norm (otherBodyRates b.1.index R - fittedRates b.1.index (current x)) ≤
    (P^v)⁻¹ at hfit
  rw [show b.1.index = 4 by rw [hb]; rfl] at hfit
  have hsmall := inv_anti₀ (show 0 < P^d by positivity) (pow_le_pow_right₀ hp hv)
  obtain ⟨hgood,hsizes⟩ := central_at_anchor (w:=R) (j:=R') (one_le_pow₀ hp)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp)) hcut hstop hn' h5
    hel.1 hel.2.1 hel.2.2 (hfit.trans hsmall) (hj.trans hsmall)
  have hle := (inv_anti₀ (show 0 < P^v by positivity) (pow_le_pow_right₀ hp hn)).trans
    (hsmall.trans hgood)
  rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at hle
  exact ⟨hle,hsizes⟩

#print axioms central_size
#print axioms central_at_anchor
#print axioms original_significant
end PaperII.RYChart
end
