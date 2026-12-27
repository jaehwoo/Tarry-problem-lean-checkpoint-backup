import RQAPivot
import RQAExtract
import RQTSignificant

/-! II1228–1273, I1585–1589. The lower bound for the transformed
transverse component uses the correction of the actual receiving label. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.RFChart (firstRate firstRate_small)
namespace PaperII.RAChart

theorem drift_at_anchor {K b : ℝ} {S : AugmentedState 5} {w j : Gp}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 5 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 5 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (ht : tyTests K b S) (ha : margin 5 K/4 ≤ |fittedRates 4 S 0|)
    (hw : coordinateL2Norm (otherBodyRates 0 w - fittedRates 0 S) ≤ b)
    (hj : |j 2| ≤ b) : b ≤ |aRate w j 4| := by
  obtain ⟨hA,hE,hF,hfit⟩ := first_ratios hK hb hb' hcut hstop hn h5 ht ha
  have h (i : Fin 5) :
      |weakest S ((0 : Fin 6).succAbove i) / weakest S 0 - otherBodyRates 0 w i| ≤ 2*b := by
    have hf := hfit i
    have hd : |otherBodyRates 0 w i - fittedRates 0 S i| ≤ b :=
      (SampleMinorVolume.abs_le_coordinateL2Norm
        (otherBodyRates 0 w - fittedRates 0 S) i).trans hw
    rw [abs_sub_comm] at hd
    exact (abs_sub_le _ (fittedRates 0 S i) _).trans ((add_le_add hf hd).trans (by linarith))
  exact first_drift (margin_pos _ hK) (margin_small _ hK) hb hcut hA
    (weakest_bound S 0) (weakest_bound S 1) hE hF (h 0) (h 3) (h 4) hj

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
    (b : Five 5) (hb : b.1 = .A) (l : (F b).Labels) (x : Input 5)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let w := aRate (slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
      (firstRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
    1 ≤ P^n * |w 4| := by
  subst s
  intro w
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.A,b.2) from Prod.ext hb rfl] at hel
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
  rw [show b.1.index = 0 by rw [hb]; rfl] at hfit
  have hsmall := inv_anti₀ (show 0 < P^d by positivity) (pow_le_pow_right₀ hp hv)
  have hgood : (P^d)⁻¹ ≤ |w 4| := drift_at_anchor (w:=R) (j:=R') (one_le_pow₀ hp)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp)) hcut hstop hn' h5
    hel.1 hel.2.1 (hfit.trans hsmall) (hj.trans hsmall)
  have hle := (inv_anti₀ (show 0 < P^v by positivity) (pow_le_pow_right₀ hp hn)).trans
    (hsmall.trans hgood)
  rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at hle
  exact hle

#print axioms drift_at_anchor
#print axioms original_significant
end PaperII.RAChart
end
