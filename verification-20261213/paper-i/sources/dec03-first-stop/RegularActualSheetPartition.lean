import JointOrbitLevel
import RegularTangentPartition
import PaperILean.AugmentedOrbitStatePolynomials
import Mathlib.Algebra.MvPolynomial.Monad

/-! The sheets of the genuine selected level and retained minor, with the
full augmented state preceding the ordinary group coordinates. -/

noncomputable section
namespace PaperI.RegularOrdinarySheets

open FirstOrder Set Matrix MvPolynomial RegularCorrectionDerivative RegularSectionDifferential RegularJointOrbit
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The selected body minor after pullback along the original upper-affine action. -/
def jointBodyMinor {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k)
    (columns : Fin 5 → Fin 6) : JointPoly k :=
  Matrix.det (fun i j => bind₁ jointOutputPoly (augmentedOrbitEntryPolynomial k (rows i) (columns j)))

theorem eval_jointBodyMinor {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k)
    (columns : Fin 5 → Fin 6) (w : AugmentedCoordinateIndex k → ℝ) (g : Fin 6 → ℝ) :
    eval (Sum.elim w g) (jointBodyMinor rows columns) =
      ((augmentedOrbitMatrix k (augmentedPullback ((augmentedStateCoordinates k).symm w) g)).submatrix
        rows columns).det := by
  rw [jointBodyMinor, RingHom.map_det]
  congr 1
  ext i j
  change eval (Sum.elim w g) (bind₁ jointOutputPoly (augmentedOrbitEntryPolynomial k (rows i) (columns j))) = _
  have h := eval₂Hom_bind₁ (RingHom.id ℝ) (Sum.elim w g) jointOutputPoly
    (augmentedOrbitEntryPolynomial k (rows i) (columns j))
  change eval (Sum.elim w g) _ = eval (fun m => eval (Sum.elim w g) (jointOutputPoly m)) _ at h
  rw [h]
  simp only [eval_jointOutputPoly]
  exact eval_augmentedOrbitEntryPolynomial _ _ _ _

def actualRegularPatch {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k)
    (columns : Fin 5 → Fin 6) (q : Fin 5 → ℝ) (B : Set (Variables k → ℝ)) :
    Set (Variables k → ℝ) :=
  {v | v ∈ B ∧ orbitOutputMap ((augmentedStateCoordinates k).symm (v ∘ Sum.inl)) rows (v ∘ Sum.inr) = q ∧
    ((augmentedOrbitMatrix k (augmentedPullback ((augmentedStateCoordinates k).symm (v ∘ Sum.inl))
      (v ∘ Sum.inr))).submatrix rows columns).det ≠ 0}

theorem definable_actualRegularPatch {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k)
    (columns : Fin 5 → Fin 6) (q : Fin 5 → ℝ) (B : Set (Variables k → ℝ))
    (hB : (univ : Set ℝ).Definable Language.ring B) :
    (univ : Set ℝ).Definable Language.ring (actualRegularPatch rows columns q B) := by
  have h := hB.inter ((definable_actual_level rows q).inter
    (realPolynomial_zero_definable (jointBodyMinor rows columns)).compl)
  convert h using 1
  ext z
  have he : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simp only [actualRegularPatch, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
  rw [← eval_jointBodyMinor, he]

set_option maxRecDepth 8000 in
/-- Every point of the actual selected level with the retained body minor,
in any jointly definable window, belongs to exactly one largest-coordinate
part. Each part has finitely many jointly indexed semialgebraic graph sheets
over coefficients and the ordinary scalar coordinate. -/
theorem actual_regular_sheet_partition (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (hCells : PublishedFiniteConnectedCover)
    {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (q : Fin 5 → ℝ) (B : Set (Variables k → ℝ)) (hB : (univ : Set ℝ).Definable Language.ring B) :
    ∃ W : Fin 6 → Set (Variables k → ℝ),
      (∀ z ∈ actualRegularPatch rows columns q B, ∃! j, z ∈ W j) ∧
      ∀ j, W j ⊆ actualRegularPatch rows columns q B ∧ HasPolynomialSignDescription (W j) ∧
        (∀ x g, Sum.elim x g ∈ W j → IsLargestKernelCoordinate
          (fderiv ℝ (orbitOutputMap ((augmentedStateCoordinates k).symm x) rows) g) j) ∧
        Nonempty (CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation (W j) j)) := by
  exact joint_ordinary_sheet_partition hCAD hQE hCells (augmentedStateCoordinates k).symm rows columns q _
    (hQE.finite_sign_description _ (definable_actualRegularPatch rows columns q B hB))
    (fun _ _ h => h.2.1) (fun _ _ h => h.2.2)
    (fun r i => jointJacobian (rows r) i) (fun x g u r => eval_jointJacobian x g rows u r)

#print axioms eval_jointBodyMinor
#print axioms definable_actualRegularPatch
#print axioms actual_regular_sheet_partition

end PaperI.RegularOrdinarySheets
