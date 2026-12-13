import PaperILean.FiniteSlopesRootCertificate

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators


noncomputable def factors : List (Coeffs × ℕ) :=
  [([-1, 2], 1), ([1, 6], 1), ([1, -3, 1], 1), ([1, 0, 4], 1), ([1, -5, 5], 1), ([1, -1, 2], 2), ([1, 6, 2], 2), ([-1, 5, -6, 1], 1), ([1, 21, 70, 35], 1), ([1, -5, 6, 6], 2), ([1, 30, 90, 20], 2), ([-1, 3, -6, -5, 15], 1), ([1, 72, 756, 1680, 630], 1), ([1, -2, 40, -60, 60], 2), ([-1, -5, -35, 0, -50, 25], 1), ([-1, -15, -160, -200, -300, 100], 2), ([1, -9, 30, -45, 75, -150, 50], 1), ([1, -3, 9, 8, 60, -180, 36], 2), ([-1, 5, -15, -200, 900, -1575, 0, 1750], 1), ([-1, -7, -266, -385, -3430, 2450, -4900, 2450], 1), ([1, -12, 58, -144, 195, -140, 50, 0, 25], 1), ([1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900], 1), ([1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500], 1), ([1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625], 1)]

abbrev n : ℕ := 24
abbrev scale : ℤ := -1912043609692567320810203199468837273600

noncomputable def factorCoeffs (i : Fin n) : Coeffs := (factors.get i).1
noncomputable def multiplicity (i : Fin n) : ℕ := (factors.get i).2

noncomputable def factor (i : Fin n) : ℝ[X] := (decode (factorCoeffs i)).map (Int.castRingHom ℝ)
noncomputable def gInt : ℤ[X] := C scale * ∏ i : Fin n, decode (factorCoeffs i) ^ multiplicity i
noncomputable def g : ℝ[X] := gInt.map (Int.castRingHom ℝ)

theorem gInt_eq_factor_list :
    gInt = C scale * decode (prod (factors.flatMap fun pair => List.replicate pair.2 pair.1)) := by
  unfold gInt
  congr 1
  exact factor_list_product factors

theorem g_eq : g = C (scale : ℝ) * ∏ i : Fin n, factor i ^ multiplicity i := by
  simp only [g, gInt, factor, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_C]
  rfl

private theorem factor_degree (i : Fin n) : (decode (factorCoeffs i)).natDegree =
    (factorCoeffs i).length - 1 := by
  fin_cases i <;> apply degree_of_list <;> decide

private theorem factor_constant (i : Fin n) : (decode (factorCoeffs i)).eval 0 ≠ 0 := by
  rw [const_eval_of_list]
  fin_cases i <;> decide

theorem degree_g : g.natDegree = 137 := by
  rw [g, natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective fun c : ℤ => (c : ℝ)),
    gInt, degree_of_factor_product _ _ _ (by decide)
      (fun i h => factor_constant i (by simp [h]))]
  simp_rw [factor_degree]
  rw [Fin.sum_univ_def]
  decide

theorem eval_zero_g : g.eval 0 ≠ 0 := by
  rw [g_eq, eval_mul, eval_C, eval_prod]
  apply mul_ne_zero (by norm_num [scale])
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_pow]
  apply pow_ne_zero
  have h : (((decode (factorCoeffs i)).eval 0 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (factor_constant i)
  rw [factor, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero]
  exact h

end PaperI.FiniteSlopes.Root9
