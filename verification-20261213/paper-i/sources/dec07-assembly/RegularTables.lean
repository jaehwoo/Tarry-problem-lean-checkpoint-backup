import RegularRosterStop
import OriginalCorrectionReadout
import Owner

/-! Use a single actual maximal-coordinate partition. All the root and sign tests,
and the nonvanishing clock, must refer to this same cover. -/
open Set Filter FirstOrder RegularIntervalPreparation
open scoped Topology
noncomputable section
namespace PaperI.ShellAssembly
open RegularSheetStop RegularOrdinarySheets RegularSectionDifferential RegularCorrectionDerivative
open RegularJointOrbit
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev Base (k : ℕ) := AugmentedCoordinateIndex k → ℝ
abbrev Frame (k : ℕ) := Variables k → ℝ

structure Chart {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k) (c : RegularClockComponent)
    (q : Fin 5 → ℝ) (M : ℝ) (j : Fin 6) where
  W : Set (Frame k)
  measurable : MeasurableSet W
  C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)
  hM : 0 ≤ M
  level : ∀ x g, Sum.elim x g ∈ W → orbitOutputMap ((augmentedStateCoordinates k).symm x) rows g = q
  minor : ∀ x g, Sum.elim x g ∈ W →
    ((augmentedOrbitMatrix k (augmentedPullback ((augmentedStateCoordinates k).symm x) g)).submatrix
      rows c.index.succAbove).det ≠ 0
  tangent : ∀ x g, Sum.elim x g ∈ W → IsLargestKernelCoordinate
    (fderiv ℝ (orbitOutputMap ((augmentedStateCoordinates k).symm x) rows) g) j
  window : ∀ x g, Sum.elim x g ∈ W → ∀ l, |g l| ≤ M

variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Fin 5 → ℝ} {M : ℝ} {j : Fin 6}

set_option maxRecDepth 10000 in
theorem charts (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (c : RegularClockComponent)
    (q : Fin 5 → ℝ) (M : ℝ) (hM : 0 ≤ M) (B : Set (Frame k))
    (hB : (univ : Set ℝ).Definable Language.ring B)
    (hw : ∀ x g, Sum.elim x g ∈ B → ∀ l, |g l| ≤ M) :
    ∃ F : ∀ j, Chart rows c q M j,
      (∀ j, (F j).W ⊆ actualRegularPatch rows c.index.succAbove q B) ∧
      ∀ z ∈ actualRegularPatch rows c.index.succAbove q B, ∃! j, z ∈ (F j).W := by
  obtain ⟨W,hu,hW⟩ := actual_regular_sheet_partition hCAD hQE hCell rows c.index.succAbove q B hB
  have hm (j : Fin 6) : MeasurableSet (W j) := by
    convert hasPolynomialSignDescription_borel (hW j).2.1
    exact BorelSpace.measurable_eq
  let F (j : Fin 6) : Chart rows c q M j := {
    W := W j
    measurable := hm j
    C := Classical.choice (hW j).2.2.2
    hM := hM
    level := fun _ _ h => ((hW j).1 h).2.1
    minor := fun _ _ h => ((hW j).1 h).2.2
    tangent := (hW j).2.2.1
    window := fun x g h => hw x g ((hW j).1 h).1 }
  exact ⟨F,fun j => (hW j).1,hu⟩

/-- A single sorted cut table, including padding and the frontier of the sheet. -/
structure Table {ρ : Type} (D : Set (ρ ⊕ Unit → ℝ)) (M : ℝ) where
  n : ℕ
  u : Fin (n+2) → (ρ → ℝ) → ℝ
  meas : ∀ i, Measurable (u i)
  sorted : ∀ x, Monotone fun i => u i x
  ends : ∀ x, (∃ l, u l x = -M) ∧ ∃ l, u l x = M
  bounds : ∀ x l, -M ≤ u l x ∧ u l x ≤ M
  frontier : ∀ x s, s ∈ Ioo (-M) M → s ∈ frontier (scalarProjectionFiber D x) → ∃ l, u l x = s

namespace Chart
open RegularArcExpressions
variable (F : Chart rows c q M j) (i : Fin F.C.count)
variable {J : Type} [Fintype J]

/-- The output retains the specialized nontrivial polynomial relation, exact cuts and
all active-branch certificates for this very table. -/
def matchesRoster (R : J → RosterExpr k) (T : Table (F.C.domain i) M) : Prop :=
  let A := fun l : J × Option Bool => rosterPredicate F.C i c.index (R l.1) l.2
  let G := fun l => sheetMagnitudeGraph F.C i c.index (R l)
  ∃ d e : ℕ, ∃ coeff : Fin d → Fin e → Base k → ℝ,
    (∀ l h, Measurable (coeff l h)) ∧ (∀ x, ∃ l h, coeff l h x ≠ 0) ∧
    (∀ l x s t, Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ G l →
      ∑ r, (∑ h, coeff r h x * s^h.val) * t^r.val = 0) ∧
    (∀ x s, (∃ l, T.u l x = s) ↔ s = -M ∨ s = M ∨ (s ∈ Ioo (-M) M ∧
      (s ∈ frontier (scalarProjectionFiber (F.C.domain i) x) ∨
        (∃ l, s ∈ frontier (scalarProjectionFiber (A l) x)) ∨
        ∃ l, ∃ z ∈ (∑ h : Fin e, Polynomial.monomial h.val (coeff l h x : ℂ)).roots, z.re = s))) ∧
    ∀ t : Fin (T.n+1), ∀ mask : J × Option Bool → Bool,
      let a := T.u t.castSucc
      let b := T.u t.succ
      let E := branchSet (F.C.domain i) A mask a b
      MeasurableSet E ∧
      (∀ x, x ∈ E ↔ a x < b x ∧ ∀ s ∈ Ioo (a x) (b x),
        RegularSheetStop.pack x s ∈ F.C.domain i ∧ (∀ l, RegularSheetStop.pack x s ∈ A l ↔ mask l = true)) ∧
      ∀ side, Stops c side M (E.indicator a) (E.indicator b) (sheetValue F.C i)

set_option maxRecDepth 12000 in
theorem roster_table (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (R : J → RosterExpr k) :
    ∃ T : Table (F.C.domain i) M, F.matchesRoster i R T := by
  let A := fun l : J × Option Bool => rosterPredicate F.C i c.index (R l.1) l.2
  let G := fun l => sheetMagnitudeGraph F.C i c.index (R l)
  have hA (l : J × Option Bool) : HasPolynomialSignDescription (A l) :=
    hQE.finite_sign_description _ (rosterPredicate_definable F.C i c.index (R l.1) l.2)
  have hG := fun l => sheetMagnitudeGraph_definable F.C i c.index (R l)
  have hone : ∀ l x s t u,
      Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ G l →
      Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) u) ∈ G l → t = u := by
    intro l x s t u ht hu
    have h := sheetMagnitudeGraph_mem F.C i c.index (R l) x s
    exact ((h t).mp ht).2.symm.trans ((h u).mp hu).2
  obtain ⟨d,e,coeff,hcoeff,hnz,hrel⟩ :=
    RegularScalarRelation.measurable_family_graph_coefficients hQE G hG hone
  obtain ⟨n,u,hu,hm,hmem,hbranch⟩ := indexed_sheet_stops hCAD hCell hQE
    (augmentedStateCoordinates k).symm rows q j F.W F.C i F.level c F.minor F.tangent
    M F.hM F.window A hA coeff hcoeff
  have hb (x : Base k) (l : Fin (n+2)) : -M ≤ u l x ∧ u l x ≤ M := by
    rcases (hmem x _).mp ⟨l,rfl⟩ with h | h | ⟨h,_⟩
    · rw [h]; exact ⟨le_rfl,by linarith [F.hM]⟩
    · rw [h]; exact ⟨by linarith [F.hM],le_rfl⟩
    · exact ⟨h.1.le,h.2.le⟩
  let T : Table (F.C.domain i) M := {
    n := n, u := u, meas := hu, sorted := hm, bounds := hb
    ends := fun x => ⟨(hmem x _).mpr (Or.inl rfl),(hmem x _).mpr (Or.inr (Or.inl rfl))⟩
    frontier := fun x s hs hf => (hmem x s).mpr (Or.inr (Or.inr ⟨hs,Or.inl hf⟩)) }
  exact ⟨T,d,e,coeff,hcoeff,hnz,hrel,hmem,hbranch⟩

#print axioms charts
#print axioms roster_table
end Chart
end PaperI.ShellAssembly
