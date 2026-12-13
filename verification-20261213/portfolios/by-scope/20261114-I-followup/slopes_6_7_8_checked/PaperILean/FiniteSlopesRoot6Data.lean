import PaperILean.FiniteSlopesRootCertificate

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators


noncomputable def factors : List (Coeffs × ℕ) :=
  [([-1, 2], 1), ([1, 6], 2), ([1, 0, 4], 2), ([1, -1, 2], 1), ([1, 6, 2], 1), ([-1, 5, -6, 1], 1), ([1, -5, 6, 6], 1), ([1, 30, 90, 20], 1), ([1, -2, 40, -60, 60], 1), ([-1, -15, -160, -200, -300, 100], 1), ([1, -3, 9, 8, 60, -180, 36], 1)]

abbrev n : ℕ := 11
abbrev scale : ℤ := 56623104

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

theorem degree_g : g.natDegree = 35 := by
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

end PaperI.FiniteSlopes.Root6
