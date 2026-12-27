import RQTStop
import RQFBody

/-! Transfer the original Tz tests to the normalized rates of exactly
the correction chosen at the receiving label. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage PaperI.CorrectionMotion
namespace PaperII.RFChart

variable {P δ τ β : ℝ} {T : Parameters 5} {Z : Agenda 5} {r m a d v γ : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem anchor_fit
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ margin 5 (P^a) / 8)
    (b : Five 5) (hb : b.1 = .Tz) (l : (F b).Labels) (x : Input 5)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hu : x ∈ (A.Q b).piece l.1) :
    let j := l.2.1.1
    let i := l.2.1.2.1
    let u := correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val
    let w := slotRate ((F b).A l.1) j i x.1 (originalUpperAffineComp x.2 u j)
    4 * (P^v)⁻¹ ≤ |w 0| + |w 1| ∧ |w 3| ≤ (P^d)⁻¹ + (P^v)⁻¹ := by
  intro j i u w
  have hp : 1 ≤ P := by linarith
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.Tz,b.2) from Prod.ext hb rfl] at hel
  have hm := stopped_fit (one_le_pow₀ hp) (pow_le_pow_right₀ hp hrank)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
    hlegal.1.2.1 hlegal.1.2.2 hel.1 hel.2.1
  have hd : |fittedRates 5 (current x) 3| ≤ (P^d)⁻¹ := hel.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := hres.anchor b l x hx e he
  specialize ha hH
  change coordinateL2Norm (otherBodyRates b.1.index w -
    fittedRates b.1.index (current x)) ≤ (P^v)⁻¹ at ha
  have hn : b.1.index = 5 := by rw [hb]; rfl
  rw [hn] at ha
  let V := fittedRates 5 (current x)
  have hbd (k : Fin 5) := (SampleMinorVolume.abs_le_coordinateL2Norm
    (otherBodyRates 5 w - V) k).trans ha
  have h0 : |w 0 - V 0| ≤ (P^v)⁻¹ := hbd 0
  have h1 : |w 1 - V 1| ≤ (P^v)⁻¹ := hbd 1
  have h3 : |w 3 - V 3| ≤ (P^v)⁻¹ := hbd 3
  rw [abs_sub_comm] at h0 h1
  change 3 * margin 5 (P^a) / 4 ≤ |V 0| + |V 1| at hm
  change |V 3| ≤ (P^d)⁻¹ at hd
  exact ⟨by linarith only [hm,hacc,(abs_sub_abs_le_abs_sub _ _).trans h0,
    (abs_sub_abs_le_abs_sub _ _).trans h1],
    by linarith only [hd,(abs_sub_abs_le_abs_sub _ _).trans h3]⟩

#print axioms anchor_fit
end PaperII.RFChart
