import MainEventAssembly
import Proposition71

/-! Paper I, I91–97. Choose the two exponent arrays before obtaining
the physical families. Use the assigned-event estimate on exactly
the families returned by the original main-theorem assembly. -/
noncomputable section
namespace PaperI.Incidence
open MainAssemblyDecember FullParentCore OriginalNets
open scoped Classical

theorem interior_exponents (k n : ℕ) :
    (chi k : ℝ)+3 < exponent k n ∧ exponent k n < (chi k : ℝ)+3+1/16 := by
  unfold exponent
  refine ⟨lt_add_of_pos_right _ (by positivity),add_lt_add_of_le_of_lt le_rfl ?_⟩
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem paper_I_main
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates)
    (cg : SharpDescent.PublishedComplexClebschGordan)
    (hermite : BalancedHermite.PublishedHermiteUniqueness)
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity)
    (hChoice : PublishedSemialgebraicDefinableChoice)
    (hPuiseux : PublishedSemialgebraicPuiseuxTail)
    (hDLMF : NecessityAnalyticDLMF.PublishedDLMFMonomial) : MainStatement := by
  have ex (k n : ℕ) : ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ (14 ≤ k →
      ∀ {Cnet : ℝ} (D : Family k (exponent k n) U V Cnet), assignedEvents D) := by
    by_cases hk : 14 ≤ k
    · obtain ⟨hp,hp'⟩ := interior_exponents k n
      obtain ⟨_,U,V,hU,hV,_,h⟩ := proposition_7_1 hIFT hCauchy cg hermite hBez hDD hCAD
        hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono hChoice hPuiseux k hk hp hp'
      exact ⟨U,V,hU,hV,fun _ _ D => (h D).1⟩
    · exact ⟨0,0,le_rfl,le_rfl,fun h => (hk h).elim⟩
  choose Ap Bp good using ex
  obtain ⟨Cnet,_,build⟩ := main_of_assigned_events
  obtain ⟨D,finish⟩ := build Ap Bp
  exact finish hDLMF (fun k hk n => (good k n).2.2 hk (D k hk n))

#print axioms paper_I_main
end PaperI.Incidence
