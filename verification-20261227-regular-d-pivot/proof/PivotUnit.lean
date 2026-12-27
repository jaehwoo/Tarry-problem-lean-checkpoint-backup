import DAllocatedTail

/-! II791 at unit length. The full modes have level none. This uses
the same representative as the estimate at every level some n. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.Quartic
namespace PaperII.DChart.Pivot

theorem unit_volume {κ ρ : Type} {r N a f : ℕ} {P L W : ℝ}
    {F : ∀ t : Five 4, Family t (P^f) L r N W} (hP : 2 ≤ P)
    (A : Universal F (P^a)) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (j : κ) :
    coefficientMeasure 4 (representative (ℓ (q j)) (g j) '' phases A q ℓ g j none) ≤
      ENNReal.ofReal (P^((a+1)*dimension 4)) := by
  refine (MeasureTheory.measure_mono ?_).trans
    ((fixed A (ℓ (q j)) (g j) none).2.2.trans (SharpUnion.bounded hP A (g j) _))
  rintro _ ⟨Y,hY,rfl⟩
  rw [phase_eq] at hY
  exact hY

#print axioms unit_volume
end PaperII.DChart.Pivot
