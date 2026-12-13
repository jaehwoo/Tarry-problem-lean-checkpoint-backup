import PaperILean.OriginalWideSeedWidths
import PaperILean.PreparationMixedJets

namespace PaperI.WideRibbon

open PaperI.Preparation
noncomputable section

/-- A short derivative is a horizontal derivative in the physical graph.
At fixed longitudinal parameter the external change is a translation. -/
theorem horizontalJet_shear (f : Plane → ℝ) (e : ℝ → ℝ) (a : ℕ) :
    horizontalJet (f ∘ shear e) a = horizontalJet f a ∘ shear e := by
  funext p
  rw [horizontalJet_eq_iteratedDeriv]
  change iteratedDeriv a (fun x => f (x + e p.2,p.2)) p.1 = horizontalJet f a (shear e p)
  rw [horizontalJet_eq_iteratedDeriv]
  exact congrFun (iteratedDeriv_comp_add_const a (fun x : ℝ => f (x,p.2)) (e p.2)) p.1

/-- I2538, at every row with at least two short derivatives. The two
derivatives are absorbed into the bounded scalar `c_yy` before preparation. -/
theorem mixedJet_shear_curvature (f : Plane → ℝ) (e : ℝ → ℝ) (i j : ℕ) :
    mixedJet (f ∘ shear e) (i+2) j = mixedJet (horizontalJet f 2 ∘ shear e) i j := by
  unfold mixedJet
  have he : horizontalJet (f ∘ shear e) (i+2) = horizontalJet (horizontalJet (f ∘ shear e) 2) i :=
    Function.iterate_add_apply derivX i 2 _
  rw [he,horizontalJet_shear f e 2]

end
end PaperI.WideRibbon
