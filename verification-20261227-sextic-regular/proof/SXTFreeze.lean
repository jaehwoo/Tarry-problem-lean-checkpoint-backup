import SXTJetSlot
import SXVSignificant
import DStoppedPoint

/-! Uniform control at the selected anchor in the signed f clock.
No division by a reference coefficient occurs. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout

open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.FChart (joint_legal joint_step)
namespace PaperII.SFChart
section Freeze
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

/-- Freeze against the actual assigned anchor, with no lower bound on
the reference magnitude. -/
private theorem slot_rel (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (w : RosterExpr 6)
    (hw : ∀ s ∈ I, w.legal ((A.F j).C.sectionMap h) b.1.index (pack x s))
    (hj : ∀ y ∈ I, ∀ s ∈ I, |(A.F j).val h x (jet w 1) s| ≤
      (2*U/2^e)^1 * (U * |(A.F j).val h x w y|))
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    Rel ε ((A.F j).val h x w (ψ (δ*y))) ((A.F j).val h x w (ψ 0)) := by
  let g := fun s => (A.F j).val h x w (ψ (δ*s))
  let d := fun s => (A.F j).val h x (jet w 1) (ψ (δ*s))
  have hd (s : ℝ) (hs : s ∈ Icc 0 4) : HasDerivWithinAt g (σ*δ * d s) (Icc 0 4) s :=
    S.step s hs w (hw _ (S.member s hs)) 0
  have hb (s : ℝ) (hs : s ∈ Icc 0 4) : |d s| ≤ (2*U/2^e) * (U * |g 0|) := by
    simpa only [pow_one] using hj _ (S.member 0 ⟨le_rfl,by norm_num⟩) _ (S.member s hs)
  simpa only [g,mul_zero] using rel_of_jet hd hb hsmall (by positivity) y hy

theorem AllJets.joint_rel (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hr : 1 ≤ r) (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 5) :
    Rel ε ((A.F j).val h x (PaperII.FChart.joint 6 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.FChart.joint 6 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.FChart.joint 6 v)
    (fun s hs => joint_legal (A.F j) h (A.T j h) t x s (S.gap hs) v)
    (fun a ha => H.joint v a ha 1 hr) y hy


def gaugeRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 6)
    (s : ℝ) : Gp := fRate (slotRate A j h x s) (firstRate A j h x s)

theorem AllJets.freeze (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 6) :
    Rel ε (gaugeRate A j h x (ψ (δ*y)) v) (gaugeRate A j h x (ψ 0) v) := by
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ 8*|σ*δ| * U^2).trans hsmall) (by positivity)
  fin_cases v
  · exact H.toD.rate_rel S hr hsmall y hy 0
  · exact H.joint_rel S hr hsmall y hy 3
  · exact show Rel ε 0 0 from by simp [PaperII.DChart.Rel]
  · exact H.joint_rel S hr hsmall y hy 4
  · exact show Rel ε 0 0 from by simp [PaperII.DChart.Rel]
  · exact show Rel ε 1 1 from by simp [PaperII.DChart.Rel,he]

theorem AllJets.freeze_scaled (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 6) :
    Rel ε ((σ*δ) * gaugeRate A j h x (ψ (δ*y)) v) ((σ*δ) * gaugeRate A j h x (ψ 0) v) :=
  (H.freeze S hr hsmall y hy v).mul _

theorem AllJets.gauge_bound (H : AllJets A j h x r U e I)
    (s : ℝ) (hs : s ∈ I) (y : ℝ) (hy : y ∈ I) (v : Fin 6) (hv : v = 0 ∨ v = 1 ∨ v = 3) :
    |gaugeRate A j h x s v| ≤ U * |gaugeRate A j h x y v| := by
  rcases hv with rfl|rfl|rfl
  · simpa only [pow_zero,one_mul] using H.rates 0 y hy 0 (Nat.zero_le _) s hs
  · simpa only [pow_zero,one_mul] using H.joint 3 y hy 0 (Nat.zero_le _) s hs
  · simpa only [pow_zero,one_mul] using H.joint 4 y hy 0 (Nat.zero_le _) s hs

def gaugeSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
  ((2:ℝ)^e)^(if i=3 then 2 else 1 : ℕ) * sSup ((fun y => |gaugeRate A j h x y i|) '' I)

theorem AllJets.gauge_span (H : AllJets A j h x r U e I) {B : ℝ} (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (v : Fin 6) (hv : v = 0 ∨ v = 1 ∨ v = 3) :
    Span B (((2:ℝ)^e)^(if v=3 then 2 else 1 : ℕ))
      (gaugeRate A j h x y v) (gaugeSpan A j h x e I v) := by
  let g := fun s => gaugeRate A j h x s v
  let S := (fun s => |g s|) '' I
  have hu : B*|g y| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact (H.gauge_bound s hs y hy v hv).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))
  have hm : |g y| ∈ S := ⟨y,hy,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) (by positivity),?_⟩
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) (by positivity)

end Freeze
#print axioms slot_rel
#print axioms AllJets.joint_rel
#print axioms AllJets.freeze
#print axioms AllJets.freeze_scaled
#print axioms AllJets.gauge_bound
#print axioms AllJets.gauge_span
end PaperII.SFChart
