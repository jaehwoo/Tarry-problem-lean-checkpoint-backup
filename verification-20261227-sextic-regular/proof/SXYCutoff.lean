import SXFResidual
import SXYPhysicalBudget

noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.SVChart

open scoped Classical
namespace PaperII.SYChart

abbrev SwapRule := Set (CoefficientSpace 6) → ℝ → ℝ → ℝ → ℝ → Set (CoefficientSpace 6)

end PaperII.SYChart
end

/-! On an occupied level, the cutoff using the second physical side
implies the logarithmic cutoff using the first. This uses precisely
the assignment appearing in the coefficient image. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.SVChart

open scoped Classical
namespace PaperII.SYChart

variable {P δ d₁ d₂ : ℝ} {κ ρ : Type} {T : Parameters 6} {r a E e : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 6)} {sub : CoefficientSpace 6 → κ → Prop} {j : κ}

theorem level_cutoff (hP : 2 ≤ P) (hd : 0 < d₁) (hle : d₁ ≤ d₂)
    (hcut : ∀ Y l j, receiveBin A q (fun i => input (FollowLabel.diagonalState (ℓ (q i)) Y) (g i)) l j → GlobalChart.length l.2 ≤ P^E/d₂)
    (hy : (rqPart A q ℓ g S sub j e).Nonempty) : (2:ℝ)^e ≤ P^E/d₁ := by
  obtain ⟨_,Y,⟨_,_,l,h₁,h₂⟩,_⟩ := hy
  have hc := hcut Y l j h₁
  change level l.2 = some e at h₂
  rw [GlobalChart.length,h₂] at hc
  exact hc.trans (div_le_div_of_nonneg_left (by positivity) hd hle)

theorem pay_two {P Q H : ℝ} {s t z : ℕ} (hP : 2 ≤ P) (hQ : P ≤ Q) (hH : 1 ≤ H)
    (hs : s ≤ z) (ht : t ≤ z) :
    ENNReal.ofReal (P^s * H^(-(148:ℝ))) + ENNReal.ofReal (Q^t * H^(-(148:ℝ))) ≤
      ENNReal.ofReal (Q^(z+1) * H^(-(148:ℝ))) := by
  have h1 : 1 ≤ Q := by linarith
  have hp := (pow_le_pow_left₀ (by linarith) hQ s).trans (pow_le_pow_right₀ h1 hs)
  have hq := pow_le_pow_right₀ h1 ht
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_succ]
  linarith only [hp,hq,mul_le_mul_of_nonneg_left (hP.trans hQ) (show 0 ≤ Q^z by positivity)]

#print axioms level_cutoff
#print axioms pay_two

end PaperII.SYChart
end
