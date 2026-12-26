import ThinUnionConditioned
import ThinEntryNullDefect
import ThinPivotNullLift
import ThinInitial

/-! I906–918. The same null lift on the actual phase provides the
original inner model, at all prescribed accuracies and all larger bounds.
No absolute bound on the fixed key enters this estimate. -/
noncomputable section
namespace PaperI.Incidence
open GaussNull FullParentCore

theorem entry_null_inner (k B e b D : ℕ) (hB : 2 ≤ B) :
    ∃ A : ℕ, ∀ {P : ℝ} {N C L : ℕ} {S : AugmentedState k}
      (w : ChartWitness e b D C B N P S), 2 ≤ P → A+L ≤ N →
      NullChartAt w.actual.graph 0 (P^b) ((P^e)⁻¹) →
      ∀ H : ℝ, P^A ≤ H → ∀ (F : CoefficientSpace k) (g : Fin 6 → ℝ),
        S.1 = originalUpperCoefficientPullback F g →
        ∃ T, CoreOriginalInnerAt T F (w.root.m-1) H (P^L)⁻¹ (originalUpperAffineComp g w.nullLift) := by
  obtain ⟨i,hi⟩ := entry_null_defect k B e b D hB
  obtain ⟨j,hj⟩ := null_conditioned k B e i
  refine ⟨i+j,?_⟩
  intro P N C L S w hp hn hnull H hH F g hF
  have hP : 1 ≤ P := by linarith
  have hm := w.root.lower
  obtain ⟨d₀,he,_,hd,_,hclose⟩ := hi (L:=L) w hp (by omega) hnull
  have ht := hj w d₀ hp hd he H ((pow_le_pow_right₀ hP (by omega : j ≤ i+j)).trans hH)
  refine ⟨w.nullDatum d₀,inner_at_fixed (by omega) hF (w.null_rows hp hnull) ht
    ?_ ?_ (w.null_mixed hp hnull)⟩
  · rw [← w.nullModelFrame_eq] at hclose
    exact hclose
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ w.root.m)]
    exact w.null_normal hp

#print axioms entry_null_inner
end PaperI.Incidence
