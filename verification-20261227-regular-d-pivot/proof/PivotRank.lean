import ChartFit
import PaperILean.OrderedSingularValueContinuity

/-! II783–785. Intersect the coordinate hyperplane with the last two
right singular directions. This keeps all repeated and zero singular values. -/
noncomputable section
open PaperI PaperI.ChartSelection
open scoped InnerProductSpace
namespace PaperII.DChart

theorem deletion_fifth {m : Type*} [Fintype m] (R : Matrix m (Fin 6) ℝ) (i : Fin 6) :
    descendingSingularValues (R.submatrix id i.succAbove) 4 ≤
      descendingSingularValues R 4 := by
  let b := (EuclideanSpace.basisFun (Fin 6) ℝ).reindex (Equiv.swap 5 i)
  obtain ⟨x,hx,hb,hR⟩ := orthonormal_flags_intersect b (orderedSingularBasis R) 4
  have hi : x i = 0 := by
    have h := hb 5 (by decide)
    simpa [b, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left] using h
  let v : V 5 := (WithLp.equiv 2 (Fin 5 → ℝ)).symm (fun j => x (i.succAbove j))
  have he : insertZero i v = x := by
    ext j
    cases j using i.succAboveCases
    · exact (inserted_zero i v).trans hi.symm
    · exact inserted_val i v _
  have hu := ordered_singular_upper_bound_of_head_zero R 4 x hR
  have hl := least_descendingSingularValue_mul_norm_le (R.submatrix id i.succAbove) v
  rw [← inserted_mul, ← inserted_norm i, he] at hl
  exact (mul_le_mul_right (norm_pos_iff.mpr hx)).mp (hl.trans hu)

theorem pivot_fifth {k : ℕ} (S : AugmentedState k) (i : Fin 6) :
    PaperI.ChartSelection.pivotMin S i ≤ augmentedOrbitSingularValues k S 4 :=
  deletion_fifth (augmentedOrbitMatrix k S) i

#print axioms deletion_fifth
#print axioms pivot_fifth
end PaperII.DChart
