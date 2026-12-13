import RegularSheetStop
import MeasurableGraphCoefficients

open Set FirstOrder RegularIntervalPreparation
noncomputable section
namespace PaperI.RegularSheetStop
open RegularOrdinarySheets RegularSectionDifferential RegularCorrectionDerivative RegularJointOrbit
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Nonzero coefficient table for a finite scalar graph family and the exact first-stop
certificate formed using all the real parts of the specialized coefficient roots. -/
def GraphPreparation {ρ I J : Type} [Fintype ρ] {j : Fin 6} {W : Set (ρ ⊕ Fin 6 → ℝ)}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) (i : Fin C.count)
    (c : RegularClockComponent) (M : ℝ) (A : I → Set (ρ ⊕ Unit → ℝ))
    (G : J → Set (ρ ⊕ (Unit ⊕ Unit) → ℝ)) : Prop :=
  ∃ d e : ℕ, ∃ coeff : Fin d → Fin e → (ρ → ℝ) → ℝ,
    (∀ l h, Measurable (coeff l h)) ∧ (∀ x, ∃ l h, coeff l h x ≠ 0) ∧
    (∀ l x s t, Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ G l →
      ∑ r, (∑ h, coeff r h x * s^h.val) * t^r.val = 0) ∧
    SheetPreparation C i c M A coeff

/-- All cut endpoints and all root coefficients are constructed. The partial graphs
allow restrictions to the domain where the corresponding frame expressions occur. -/
theorem actual_regular_graph_stops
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
          ∀ i : Fin C.count, ∀ {I J : Type} [Fintype I] [Fintype J]
            (A : I → Set (AugmentedCoordinateIndex k ⊕ Unit → ℝ)),
            (∀ l, HasPolynomialSignDescription (A l)) →
            ∀ G : J → Set (AugmentedCoordinateIndex k ⊕ (Unit ⊕ Unit) → ℝ),
              (∀ l, (univ : Set ℝ).Definable Language.ring (G l)) →
              (∀ l x s t u,
                Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ G l →
                Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) u) ∈ G l → t = u) →
              GraphPreparation C i c M A G := by
  obtain ⟨W,hparts,hW⟩ := actual_regular_indexed_stops hCAD hCell hQE rows c q M hM B hB hwindow
  refine ⟨W,hparts,?_⟩
  intro j
  obtain ⟨hsub,C,H⟩ := hW j
  refine ⟨hsub,C,?_⟩
  intro i I J _ _ A hA G hG hone
  obtain ⟨d,e,coeff,hm,hn,hrel⟩ := RegularScalarRelation.measurable_family_graph_coefficients hQE G hG hone
  exact ⟨d,e,coeff,hm,hn,hrel,H i A hA coeff hm⟩

#print axioms actual_regular_graph_stops
end PaperI.RegularSheetStop
