import RegularGraphStop
import RegularRosterReadouts

open Set FirstOrder RegularIntervalPreparation
noncomputable section
namespace PaperI.RegularSheetStop
open RegularArcExpressions RegularOrdinarySheets RegularSectionDifferential RegularCorrectionDerivative RegularJointOrbit
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Domain, negative-value and positive-value tests, in that order, for one readout.
An active zero belongs only to its domain; an absent expression belongs to none. -/
def rosterPredicate {k : ℕ} {P : Set (SheetInput k)}
    {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k) :
    Option Bool → Set (SheetInput k)
  | none => sheetRosterDomain C i j e
  | some false => {x | x ∈ sheetRosterDomain C i j e ∧ e.eval (C.sectionMap i) j x < 0}
  | some true => {x | x ∈ sheetRosterDomain C i j e ∧ 0 < e.eval (C.sectionMap i) j x}

theorem rosterPredicate_definable {k : ℕ} {P : Set (SheetInput k)}
    {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k)
    (tag : Option Bool) : (univ : Set ℝ).Definable Language.ring (rosterPredicate C i j e tag) := by
  rcases tag with _ | (_ | _)
  · exact selectedFunctionGraph_domain_definable _ _ (sheet_roster_graph C i j e)
  · apply sheet_roster_locus C i j e (Iio 0)
    simpa only [MvPolynomial.eval_X,map_zero,mem_Iio] using
      realPolynomial_lt_definable (MvPolynomial.X (() : Unit)) 0
  · apply sheet_roster_locus C i j e (Ioi 0)
    simpa only [MvPolynomial.eval_X,map_zero,mem_Ioi] using
      realPolynomial_lt_definable (0 : MvPolynomial Unit ℝ) (MvPolynomial.X ())

/-- Paper I, I1424--1434 and the stopping comparisons in I1442. The only
geometric input is the fixed definable window inside the physical bound.
The finite roster can be chosen separately on each fixed sheet before the coefficient
parameter. Its actual domains, signed-value predicates and |w| graphs are constructed. -/
theorem actual_regular_roster_stops
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hQE : PublishedRealSemialgebraicity) {k : ℕ}
    (rows : Fin 5 → AugmentedCoordinateIndex k) (c : RegularClockComponent)
    (q : Fin 5 → ℝ) (M : ℝ) (hM : 0 ≤ M) (B : Set (Variables k → ℝ))
    (hB : (univ : Set ℝ).Definable Language.ring B)
    (hwindow : ∀ x g, Sum.elim x g ∈ B → ∀ l, |g l| ≤ M) :
    ∃ W : Fin 6 → Set (Variables k → ℝ),
      (∀ z ∈ actualRegularPatch rows c.index.succAbove q B, ∃! j, z ∈ W j) ∧
      ∀ j, W j ⊆ actualRegularPatch rows c.index.succAbove q B ∧
        ∃ C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation (W j) j),
          ∀ i : Fin C.count, ∀ {J : Type} [Fintype J] (roster : J → RosterExpr k),
            GraphPreparation C i c M
              (fun l : J × Option Bool => rosterPredicate C i c.index (roster l.1) l.2)
              (fun l => sheetMagnitudeGraph C i c.index (roster l)) := by
  obtain ⟨W,hparts,hW⟩ := actual_regular_graph_stops hCAD hCell hQE rows c q M hM B hB hwindow
  refine ⟨W,hparts,?_⟩
  intro j
  obtain ⟨hsub,C,H⟩ := hW j
  refine ⟨hsub,C,?_⟩
  intro i J _ roster
  apply H i
  · intro l
    exact hQE.finite_sign_description _ (rosterPredicate_definable C i c.index (roster l.1) l.2)
  · exact fun l => sheetMagnitudeGraph_definable C i c.index (roster l)
  · intro l x s t u ht hu
    have h := sheetMagnitudeGraph_mem C i c.index (roster l) x s
    exact ((h t).mp ht).2.symm.trans ((h u).mp hu).2

#print axioms rosterPredicate_definable
#print axioms actual_regular_roster_stops
end PaperI.RegularSheetStop
