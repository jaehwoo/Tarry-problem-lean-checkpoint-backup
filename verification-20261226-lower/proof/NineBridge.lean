import PaperILean.FiniteSlopesComplete9
import Mathlib.Data.Complex.Basic

/-! Supplement S1442–1448 and S1583–1617. Verify the archived degree-nine
matrix against the displayed factor list. Transfer the squarefree product
through ℚ to remove the real slope restriction. -/
namespace PaperI.FiniteSlopes.SupplementNine
open DetCertificate RootCertificate Polynomial

theorem displayed_factors :
    Root9.factors = [([-1, 2], 1), ([1, 6], 1), ([1, -3, 1], 1), ([1, 0, 4], 1), ([1, -5, 5], 1), ([1, -1, 2], 2), ([1, 6, 2], 2), ([-1, 5, -6, 1], 1), ([1, 21, 70, 35], 1), ([1, -5, 6, 6], 2), ([1, 30, 90, 20], 2), ([-1, 3, -6, -5, 15], 1), ([1, 72, 756, 1680, 630], 1), ([1, -2, 40, -60, 60], 2), ([-1, -5, -35, 0, -50, 25], 1), ([-1, -15, -160, -200, -300, 100], 2), ([1, -9, 30, -45, 75, -150, 50], 1), ([1, -3, 9, 8, 60, -180, 36], 2), ([-1, 5, -15, -200, 900, -1575, 0, 1750], 1), ([-1, -7, -266, -385, -3430, 2450, -4900, 2450], 1), ([1, -12, 58, -144, 195, -140, 50, 0, 25], 1), ([1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900], 1), ([1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500], 1), ([1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625], 1)] := rfl

theorem block_sizes : ((List.range 18).map fun w => blockSize 9 (w+1)) =
    [2,4,6,9,12,16,20,25,30,25,20,16,12,9,6,4,2,1] := by decide +kernel

theorem actual_det (t : ℝ) :
    (orderedSourceMatrix 9 t 1 1).det = Root9.g.eval t := by
  rw [orderedSourceMatrix_det, Actual9.determinant_shape _ _ _ one_ne_zero]
  simp

theorem constant_term : Root9.gInt.eval 0 = -1912043609692567320810203199468837273600 := by
  rw [Root9.gInt, eval_mul, eval_C, eval_prod]
  simp_rw [eval_pow, const_eval_of_list]
  rw [Fin.prod_univ_def]
  decide +kernel

private theorem deg (i : Fin 24) : (decode (Root9.factorCoeffs i)).natDegree =
    (Root9.factorCoeffs i).length - 1 := by
  fin_cases i <;> apply degree_of_list <;> decide

private theorem nz (i : Fin 24) : decode (Root9.factorCoeffs i) ≠ 0 := by
  have h : (decode (Root9.factorCoeffs i)).eval 0 ≠ 0 := by
    rw [const_eval_of_list]
    fin_cases i <;> decide
  intro e
  exact h (by rw [e, eval_zero])

theorem degree_distinct : (∏ i : Fin 24, decode (Root9.factorCoeffs i)).natDegree = 112 := by
  rw [natDegree_prod _ _ (fun i _ => nz i)]
  simp_rw [deg]
  rw [Fin.sum_univ_def]
  decide

noncomputable def fact (K : Type*) [Field K] (i : Fin 24) : K[X] :=
  (decode (Root9.factorCoeffs i)).map (Int.castRingHom K)

theorem cast_distinct (K : Type*) [Field K] [CharZero K] :
    (∏ i, fact ℚ i).map (algebraMap ℚ K) = ∏ i, fact K i := by
  have e : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
    exact RingHom.eq_intCast' _
  simp only [fact, Polynomial.map_prod, Polynomial.map_map, e]

theorem distinct_separable (K : Type*) [Field K] [CharZero K] :
    (∏ i, fact K i).Separable := by
  rw [← cast_distinct, separable_map, ← separable_map (algebraMap ℚ ℝ), cast_distinct]
  exact Root9.distinct_separable

theorem root_bound (K : Type*) [Field K] [CharZero K] (x : K) :
    (Root9.gInt.map (Int.castRingHom K)).rootMultiplicity x ≤ 2 := by
  have h : Root9.gInt.map (Int.castRingHom K) =
      C (Root9.scale : K) * ∏ i : Fin 24, fact K i ^ Root9.multiplicity i := by
    simp only [Root9.gInt, fact, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_C]
    rfl
  rw [h]
  apply multiplicity_le_two _ _ _ _ (Int.cast_ne_zero.mpr (by decide : Root9.scale ≠ 0))
    (distinct_separable K)
  intro i _
  fin_cases i <;> decide

theorem complex_roots (z : ℂ) :
    (Root9.gInt.map (Int.castRingHom ℂ)).rootMultiplicity z ≤ 2 :=
  root_bound ℂ z

#print axioms displayed_factors
#print axioms block_sizes
#print axioms actual_det
#print axioms constant_term
#print axioms degree_distinct
#print axioms distinct_separable
#print axioms root_bound
#print axioms complex_roots
#print axioms Actual9.original_matrix_entry
#print axioms Actual9.finite_degree_slope_selection
#print axioms Root9.degree_g
end PaperI.FiniteSlopes.SupplementNine
