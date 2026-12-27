import YSMatrix
import YFullMinor

/-! II1037. The four samples may differ from their nominal times.
Control all twelve entries at every sample by the same tolerance. -/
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

open PaperI.SamplingScaling PaperII.AChart

variable {a s t' η : ℝ} {m : Model}

def Kind (m : Model) (a : ℝ) : Prop := (m = .Md ∧ a = 0) ∨ (m = .Cd ∧ a = 1)

theorem model_entries (h : Kind m a) (t : Fin m.m) (i : Fin 3) :
    (∀ j : Fin 3, model a t.val (basisRow i) j.castSucc = sourceLinear (modelStates m t) i j) ∧
      model a t.val (basisRow i) 3 = sourceShift (modelStates m t) i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor
  all_goals
    try intro j'
    fin_cases i
    all_goals
      try fin_cases j'
    all_goals simp [model,basisRow,sourceLinear,sourceShift,modelStates,modelStatesQ,normalizedStateQ]

theorem sample_time (ha : a = 0 ∨ a = 1) (hs : s ∈ Icc (0:ℝ) 4)
    (ht : t' ∈ Icc (0:ℝ) 4) (he : |s-t'| ≤ η) (i : Fin 3) (j : Fin 4) :
    |model a s (basisRow i) j - model a t' (basisRow i) j| ≤ 8*η := by
  have h0 := (abs_nonneg _).trans he
  have h1 : |s| ≤ 4 := by rw [abs_of_nonneg hs.1];exact hs.2
  have h2 : |t'| ≤ 4 := by rw [abs_of_nonneg ht.1];exact ht.2
  have h3 : |s^2/2-t'^2/2| ≤ 8*η := by
    rw [show s^2/2-t'^2/2=(s-t')*(s+t')/2 by ring,abs_div]
    have h4 := pairs he ((abs_add_le _ _).trans (add_le_add h1 h2))
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h4 : |s^3/6-t'^3/6| ≤ 8*η := by
    rw [show s^3/6-t'^3/6=(s-t')*(s*s+s*t'+t'*t')/6 by ring,abs_div]
    have h4 := pairs he ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (pairs h1 h1) (pairs h1 h2))) (pairs h2 h2)))
    rw [abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith
  have h5 : |s-t'| ≤ 8*η := by linarith
  have h6 : 0 ≤ 8*η := by positivity
  rcases ha with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
    simp [model,basisRow,h3,h4,h5,h6]

#print axioms model_entries
#print axioms sample_time
end PaperII.YChart.Swap

