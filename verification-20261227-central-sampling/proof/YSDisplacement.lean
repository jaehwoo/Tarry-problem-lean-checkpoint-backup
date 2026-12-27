import YSActual
import YSJets
import YSCoefficient
import AYExtract

/-! The estimate for the exact displacement u_* on one prepared
interval. H is its dyadic length, U and V are the two original
gauge displacements with the unit lower cutoff. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperII.DChart (signed_rate_bound)

def exactSize (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 4) (e : ℕ) (I : Set ℝ) :=
  (2:ℝ)^e * sSup ((fun s => |uRate A j h x s|) '' I)

theorem sup_u {H C : ℝ} (hH : 0 < H) (hg : I.Nonempty)
    {m : ℝ → ℝ} (h : ∀ y ∈ I, H*|m y| ≤ C) :
    H*sSup ((fun s => |m s|) '' I) ≤ C := by
  rw [mul_comm,← le_div_iff₀ hH]
  apply csSup_le (hg.image _)
  rintro _ ⟨s,hs,rfl⟩
  rw [le_div_iff₀ hH,mul_comm]
  exact h _ hs

theorem AllJets.displacement (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hr : 1 ≤ r)
    {B : ℝ} (hB : 1 ≤ B) (hU : 0 ≤ U) (hu : U ≤ B) (hg : I.Nonempty)
    (hK : 1 ≤ K) (hs : 1+5*(Wbound 4 b.1 K)^2 ≤ B)
    (hb : ∀ y ∈ I, 1 ≤ B*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    exactSize A j h x e I ≤ 4*B^6*(V/H)*(1+R*V/H) := by
  intro H R V
  have hH : 0 < H := by unfold H; positivity
  apply sup_u hH hg
  intro y hy
  let u := slotRate A j h x y
  let v := firstRate A j h x y
  apply coefficient_bound (u:=u) (v:=v) hH hB (le_max_left _ _) (hb y hy)
  · exact (ha.toY.gauge_span hu _ hy 0 (.inl rfl)).1.trans (le_max_right _ _)
  · exact (ha.toY.gauge_span hu _ hy 3 (.inr (.inr (.inl rfl)))).1.trans (le_max_right _ _)
  · exact fun i => (signed_rate_bound hest hK y hy i).trans hs
  intro i
  have hq : |v i| ≤ 2*U/H*(U*|u i|) := by
    simpa only [pow_one] using ha.rates i y hy 1 hr y hy
  calc
    _ ≤ H*(2*U/H*(U*|u i|)) := mul_le_mul_of_nonneg_left hq hH.le
    _ = 2*U^2*|u i| := by field_simp; ring
    _ ≤ _ := by gcongr

#print axioms sup_u
#print axioms AllJets.displacement
end PaperII.YChart.Swap

