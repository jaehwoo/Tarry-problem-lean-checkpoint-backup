import YGrouped
import DTagScale

/-! II1039–1054. The full cubic and mixed branches use the same
lower determinant price for the last summation. Keep the choice of
branch among the two signs so that the levels remain common. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.YChart.Swap

def PhysicalSamples (P K β D H R V W M : ℝ) (J : CoefficientSpace 4) (level : ℝ) : Prop :=
  ∃ h : Tuple 3, Window K J h ∧ Alternative 4 P (H^51*W^9/D) β h ∧ h 0 = 0 ∧
    ∀ i : Fin 3, Inside H R V W M (h i.succ) ∧
      |h i.succ 1-level*((i.val:ℝ)+1)| ≤ 1/2

variable {P K β D H R V W M B C level R' V' W' : ℝ} {J : CoefficientSpace 4}

theorem lower_price {p q : ℝ} {h : Tuple 3} (hp : p ≤ q) (hh : Alternative 4 P q β h) :
    Alternative 4 P p β h := by
  rcases hh with ⟨r,hr⟩|⟨h',⟨r,hr⟩,hc⟩
  · exact Or.inl ⟨r,hp.trans hr⟩
  · exact Or.inr ⟨h',⟨r,hp.trans hr⟩,hc⟩

theorem doubled {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : index (2*u) = index (2*v)) : u ≤ 2*v ∧ 2*v ≤ 4*u := by
  have hx : 1 ≤ 2*u := by linarith
  have hy : 1 ≤ 2*v := by linarith
  exact ⟨by linarith only [twice hx hy he],by linarith only [twice hy hx he.symm]⟩

theorem PhysicalSamples.retarget (hs : PhysicalSamples P K β D H R V W M J level)
    (hD : 0 < D) (hC : 4^9*D ≤ C) (hH : 1 ≤ H) (hM : 0 ≤ M) (hB : M ≤ B)
    (hR : 1 ≤ R) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hR' : 1 ≤ R') (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (hr : index (2*R) = index (2*R')) (hv : index (2*V) = index (2*V'))
    (hw : index (2*W) = index (2*W')) :
    PhysicalSamples P K β C H (2*R') (2*V') (2*W') B J level := by
  obtain ⟨h,hwin,halt,h0,hbox⟩ := hs
  have hu := (doubled hR hR' hr).1
  have hh := (doubled hV hV' hv).1
  obtain ⟨hz,hw'⟩ := doubled hW hW' hw
  refine ⟨h,hwin,lower_price ?_ halt,h0,?_⟩
  · have hc : 0 < C := lt_of_lt_of_le (by positivity) hC
    rw [div_le_div_iff₀ hc hD]
    calc
      _ ≤ H^51*(4*W)^9*D := by gcongr
      _ = H^51*W^9*(4^9*D) := by ring
      _ ≤ _ := by gcongr
  have hb : 0 ≤ B := hM.trans hB
  intro i
  obtain ⟨⟨a,b,c,d,e,f⟩,he⟩ := hbox i
  exact ⟨⟨a.trans (by gcongr),b.trans (by gcongr),c.trans (by gcongr),
    d.trans (by gcongr),e.trans (by gcongr),f.trans (by gcongr)⟩,he⟩

#print axioms lower_price
#print axioms doubled
#print axioms PhysicalSamples.retarget

end PaperII.YChart.Swap
