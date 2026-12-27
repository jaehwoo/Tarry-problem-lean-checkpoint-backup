import YSTimeGrid
import YOriginal

/-! II1039. Transport the minor for the yPath frames to the original
picked tuple, with one common bounded anchor and bounded right moves. -/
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

open PaperII.DChart (RightMove common_left_minor moved_gram signed_rate_bound)

theorem move_norm {a : Gp} {c τ : ℝ} (h0 : ‖a‖ ≤ 1/2) (ht : |τ| ≤ c) :
    ‖move a τ‖ ≤ 1+c := by
  have hc := (abs_nonneg _).trans ht
  have hu (i : Fin 6) : |a i| ≤ 1 :=
    (norm_le_pi_norm a i).trans (h0.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have hv (i : Fin 6) := (hu i).trans (le_add_of_nonneg_right hc : (1:ℝ) ≤ 1+c)
  rw [move_eq]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (abs_add_le _ _).trans (add_le_add (hu 0) ht)
  · exact hv 1
  · exact hv 2
  · exact hv 3
  · exact hv 4
  · exact hv 5

theorem y_moves {c D : ℝ} {T : ℕ → ℝ} (hT : TimeGrid ε T)
    (h0 : ‖f 0‖ ≤ 1/2) (hD : 1+c ≤ D)
    (hτ : ∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (δ*y)) 2| ≤ c) :
    ∃ l : Gp, ∀ i, RightMove D (picked .Md f δ T i)
      (originalUpperAffineComp l (yPath A j h x f ψ δ (T i.val))) := by
  let a := fun s => f (δ*s)
  let τ := fun s => slotRate A j h x (ψ (δ*s)) 2
  have hh : ‖a 0‖ ≤ 1/2 := by simpa only [a,mul_zero] using h0
  have hl := move_norm hh (hτ _ ⟨le_rfl,by norm_num⟩)
  refine ⟨move (a 0) (τ 0),picked_moves .Md hT (based_zero a τ) hD hl ?_⟩
  intro s hs
  refine ⟨shearFrame (-τ s),change_bound ?_,(recover a τ s).symm⟩
  rw [abs_neg]
  exact (hτ s hs).trans (le_add_of_nonneg_left zero_le_one)

theorem y_alternative (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ {K M : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
      {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
      {x : Base 4} {δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ},
    ∀ (c Δ : ℝ) (T : ℕ → ℝ), TimeGrid ε T → ‖f 0‖ ≤ 1/2 → 1+c ≤ P^a →
    (∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (δ*y)) 2| ≤ c) →
    Minor 4 Δ (r:=3) (fun i => yPath A j h x f ψ δ (T i.val)) →
    Alternative 4 P Δ β (picked .Md f δ T) := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ K M b q A j h x δ ε f ψ c Δ T hT h0 hc hτ hm
  obtain ⟨l,hl⟩ := y_moves hT h0 hc hτ
  exact Or.inr ⟨_,common_left_minor l hm,hn P β hP hβ _ _ hl⟩

#print axioms move_norm
#print axioms y_moves
#print axioms y_alternative
end PaperII.YChart.Swap

