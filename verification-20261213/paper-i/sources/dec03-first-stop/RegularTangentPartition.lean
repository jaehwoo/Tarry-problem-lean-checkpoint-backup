import RegularOrdinarySheets
import PaperILean.FiniteDefinableSelection

/-! Define the largest-ordinary-coordinate partition in the joint variables,
with a fixed first-coordinate convention when several absolute values coincide. -/

noncomputable section
namespace PaperI.RegularOrdinarySheets

open Set FirstOrder Matrix RegularCorrectionDerivative RegularSectionDifferential
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def largestChartSet {α : Type} (D : (α → ℝ) → (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ))
    (j : Fin 6) : Set (α → ℝ) := {z | IsLargestKernelCoordinate (D z) j}

/-- Quantifying over ordinary tangent vectors gives a first-order formula for
each largest-coordinate part whenever the Jacobian entries are joint polynomials. -/
theorem largestChartSet_definable {α : Type} [Fintype α]
    (D : (α → ℝ) → (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ))
    (Q : Fin 5 → Fin 6 → MvPolynomial α ℝ)
    (hQ : ∀ z u r, D z u r = ∑ i, MvPolynomial.eval z (Q r i) * u i) (j : Fin 6) :
    (univ : Set ℝ).Definable Language.ring (largestChartSet D j) := by
  let T := α ⊕ Fin 6
  let U (i : Fin 6) : MvPolynomial T ℝ := MvPolynomial.X (Sum.inr i)
  let row (r : Fin 5) : MvPolynomial T ℝ :=
    ∑ i, (MvPolynomial.rename Sum.inl (Q r i)) * U i
  have hrow (z : α → ℝ) (u : Fin 6 → ℝ) (r : Fin 5) :
      MvPolynomial.eval (Sum.elim z u) (row r) = D z u r := by
    simp [row, U, hQ, MvPolynomial.eval_rename, Function.comp_def]
  have hker := realDefinable_finite_all (fun r => realPolynomial_zero_definable (row r))
  have hmax := realDefinable_finite_all (fun i => realPolynomial_le_definable (U i ^ 2) (U j ^ 2))
  have h := realDefinable_forall (hker.compl.union hmax)
  convert h using 1
  ext z
  change (∀ u, D z u = 0 → ∀ i, |u i| ≤ |u j|) ↔ ∀ u : Fin 6 → ℝ,
    (¬ ∀ r, MvPolynomial.eval (Sum.elim z u) (row r) = 0) ∨
      ∀ i, MvPolynomial.eval (Sum.elim z u) (U i ^ 2) ≤ MvPolynomial.eval (Sum.elim z u) (U j ^ 2)
  simp only [hrow, U, map_pow, MvPolynomial.eval_X, Sum.elim_inr, sq_le_sq, funext_iff,
    Pi.zero_apply, imp_iff_not_or]

/-- The joint regular level patch is partitioned among the six choices of
ordinary coordinate. Each part admits a simultaneous finite semialgebraic
cover over (coefficients,s). The level, pivot and derivative are the actual orbit data. -/
theorem joint_ordinary_sheet_partition
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (hCells : PublishedFiniteConnectedCover)
    {ρ : Type} [Fintype ρ] {k : ℕ} (S : (ρ → ℝ) → AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (q : Fin 5 → ℝ) (U : Set ((ρ ⊕ Fin 6) → ℝ))
    (hU : HasPolynomialSignDescription U)
    (hlevel : ∀ x g, Sum.elim x g ∈ U → orbitOutputMap (S x) rows g = q)
    (hpivot : ∀ x g, Sum.elim x g ∈ U →
      ((augmentedOrbitMatrix k (augmentedPullback (S x) g)).submatrix rows columns).det ≠ 0)
    (Q : Fin 5 → Fin 6 → MvPolynomial (ρ ⊕ Fin 6) ℝ)
    (hQ : ∀ x g u r, fderiv ℝ (orbitOutputMap (S x) rows) g u r =
      ∑ i, MvPolynomial.eval (Sum.elim x g) (Q r i) * u i) :
    ∃ W : Fin 6 → Set ((ρ ⊕ Fin 6) → ℝ),
      (∀ z ∈ U, ∃! j, z ∈ W j) ∧
      (∀ j, W j ⊆ U ∧ HasPolynomialSignDescription (W j) ∧
        (∀ x g, Sum.elim x g ∈ W j →
          IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) g) j) ∧
        Nonempty (CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation (W j) j))) := by
  let D (z : (ρ ⊕ Fin 6) → ℝ) := fderiv ℝ (orbitOutputMap (S (z ∘ Sum.inl)) rows) (z ∘ Sum.inr)
  have he (z : (ρ ⊕ Fin 6) → ℝ) : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext i; cases i <;> rfl
  have hD (j : Fin 6) := largestChartSet_definable D Q (fun z u r => by
    simpa only [he] using hQ (z ∘ Sum.inl) (z ∘ Sum.inr) u r) j
  let W (j : Fin 6) := U ∩ firstFiniteEligible (largestChartSet D) Fin.val j
  have hsign (j : Fin 6) : HasPolynomialSignDescription (W j) :=
    hQE.finite_sign_description _ ((hasPolynomialSignDescription_definable hU).inter
      (firstFiniteEligible_definable _ _ hD j))
  refine ⟨W, ?_, fun j => ?_⟩
  · intro z hz
    have hreg := hpivot (z ∘ Sum.inl) (z ∘ Sum.inr) (by simpa only [he] using hz)
    have hx : ∃ j, z ∈ largestChartSet D j := exists_largest_coordinate _ _ _ _ hreg
    obtain ⟨j,hj⟩ := firstFiniteEligible_exists (largestChartSet D) Fin.val hx
    exact ⟨j, ⟨hz,hj⟩, fun i hi => firstFiniteEligible_unique Fin.val_injective hi.2 hj⟩
  · have ht (x : ρ → ℝ) (g : Fin 6 → ℝ) (hg : Sum.elim x g ∈ W j) :
        IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) g) j := hg.2.1
    exact ⟨inter_subset_left, hsign j, ht, joint_ordinary_sheet_cover hCAD hQE hCells S rows q j
      (W j) (hsign j) (fun x g hg => hlevel x g hg.1) ht⟩

#print axioms largestChartSet_definable
#print axioms joint_ordinary_sheet_partition

end PaperI.RegularOrdinarySheets
