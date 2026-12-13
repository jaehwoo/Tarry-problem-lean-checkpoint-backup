import PaperILean.FiniteSlopesDetCertificate
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith

/-! Check Bézout identities with integer coefficients, then infer the
multiplicity bounds over any characteristic-zero field. -/

namespace PaperI.FiniteSlopes.RootCertificate

open Polynomial DetCertificate
open scoped BigOperators

noncomputable def derivativeCoeffs : ℕ → Coeffs → Coeffs
  | _, [] => []
  | k, a :: rest => (k * a) :: derivativeCoeffs (k + 1) rest

theorem decode_derivativeCoeffs (a : Coeffs) (k : ℕ) :
    decode (derivativeCoeffs k a) = C (k : ℤ) * decode a + X * (decode a).derivative := by
  induction a generalizing k with
  | nil => simp [derivativeCoeffs, decode]
  | cons a rest ih =>
    simp only [derivativeCoeffs, decode, ih, Nat.cast_add, Nat.cast_one, derivative_add,
      derivative_mul, derivative_C, derivative_X, one_mul, zero_add, map_mul, map_add, map_one]
    ring

noncomputable def derivativeList : Coeffs → Coeffs
  | [] => []
  | _ :: rest => derivativeCoeffs 1 rest

theorem decode_derivativeList (a : Coeffs) : decode (derivativeList a) = (decode a).derivative := by
  cases a with
  | nil => simp [derivativeList, decode]
  | cons a rest => simp [derivativeList, decode, decode_derivativeCoeffs, derivative_mul]

theorem bezout {K : Type*} [Field K] [CharZero K] {p q s t : Coeffs} {c : ℤ}
    (hc : c ≠ 0) (check : same (add (mul s p) (mul t q)) [c] = true) :
    IsCoprime ((decode p).map (Int.castRingHom K)) ((decode q).map (Int.castRingHom K)) := by
  have h := congrArg (Polynomial.map (Int.castRingHom K)) (same_sound check)
  simp only [decode_add, decode_mul, decode_singleton, Polynomial.map_add, Polynomial.map_mul,
    map_C] at h
  change _ = C (c : K) at h
  have hcK : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hu : C ((c : K)⁻¹) * C (c : K) = 1 := by rw [← map_mul, inv_mul_cancel₀ hcK, map_one]
  refine ⟨C ((c : K)⁻¹) * (decode s).map (Int.castRingHom K),
    C ((c : K)⁻¹) * (decode t).map (Int.castRingHom K), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, hu]

theorem separable_of_check {K : Type*} [Field K] [CharZero K] {p s t : Coeffs} {c : ℤ}
    (hc : c ≠ 0) (check : same (add (mul s p) (mul t (derivativeList p))) [c] = true) :
    ((decode p).map (Int.castRingHom K)).Separable := by
  simpa only [Separable, decode_derivativeList, derivative_map] using
    (bezout (K := K) hc check)

theorem degree_of_list {as : Coeffs} {n : ℕ} (hlen : as.length = n + 1)
    (ha : as.getD n 0 ≠ 0) : (decode as).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rwa [decode_cons_get])
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [decode_cons_get, List.getD_eq_default _ _ (by omega)]

theorem const_eval_of_list (as : Coeffs) : (decode as).eval 0 = as.getD 0 0 := by
  rw [← coeff_zero_eq_eval_zero, decode_cons_get]

theorem factor_list_product (factors : List (Coeffs × ℕ)) :
    (∏ i : Fin factors.length, decode (factors.get i).1 ^ (factors.get i).2) =
      decode (prod (factors.flatMap fun pair => List.replicate pair.2 pair.1)) := by
  rw [Fin.prod_univ_def]
  have hmap := congrArg (fun l : List (Coeffs × ℕ) => (l.map fun p => decode p.1 ^ p.2).prod)
    (List.finRange_map_get factors)
  simp only [List.map_map, Function.comp_def] at hmap
  rw [hmap]
  clear hmap
  induction factors with
  | nil => simp [prod_nil]
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, prod_decode_append, ih]
    congr 1
    simp [decode_prod, List.map_replicate, List.prod_replicate]

theorem degree_of_factor_product {ι : Type*} [Fintype ι] (f : ι → ℤ[X])
    (e : ι → ℕ) (c : ℤ) (hc : c ≠ 0) (hf : ∀ i, f i ≠ 0) :
    (C c * ∏ i, f i ^ e i).natDegree = ∑ i, e i * (f i).natDegree := by
  rw [natDegree_mul (C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf i)),
    natDegree_C, zero_add, natDegree_prod _ _ (fun i _ => pow_ne_zero _ (hf i))]
  simp [natDegree_pow, mul_comm]

theorem rootMultiplicity_power {K : Type*} [Field K] (p : K[X]) (hp : p ≠ 0)
    (x : K) (m : ℕ) :
    (p ^ m).rootMultiplicity x = m * p.rootMultiplicity x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

private theorem rootMultiplicity_prod {K ι : Type*} [Field K] (f : ι → K[X])
    (x : K) (s : Finset ι) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).rootMultiplicity x = ∑ i ∈ s, (f i).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs (i) (hi : i ∈ s) := hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul
      (mul_ne_zero (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs)), ih hs]

/-- A squarefree distinct-factor product allows at most one factor to vanish.
The pointwise exceptional-factor condition handles the D8 factor at t = 1. -/
theorem multiplicity_le_two {K ι : Type*} [Field K] [Fintype ι]
    (f : ι → K[X]) (exponents : ι → ℕ) (c x : K) (hc : c ≠ 0)
    (hs : (∏ i, f i).Separable)
    (hm : ∀ i, (f i).IsRoot x → exponents i ≤ 2) :
    (C c * ∏ i, f i ^ exponents i).rootMultiplicity x ≤ 2 := by
  classical
  have hfn (i : ι) : f i ≠ 0 := by
    have hprod := hs.ne_zero
    exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hfn i))),
      rootMultiplicity_C, zero_add, rootMultiplicity_prod _ _ _ (fun i _ => pow_ne_zero _ (hfn i))]
  simp_rw [rootMultiplicity_power _ (hfn _)]
  have hone : ∑ i, (f i).rootMultiplicity x ≤ 1 := by
    rw [← rootMultiplicity_prod f x _ (fun i _ => hfn i)]
    exact rootMultiplicity_le_one_of_separable hs x
  calc
    _ ≤ ∑ i, 2 * (f i).rootMultiplicity x := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (f i).IsRoot x
      · exact Nat.mul_le_mul_right _ (hm i hi)
      · rw [rootMultiplicity_eq_zero hi, mul_zero, mul_zero]
    _ = 2 * ∑ i, (f i).rootMultiplicity x := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 1 := Nat.mul_le_mul_left _ hone
    _ = 2 := by simp

end PaperI.FiniteSlopes.RootCertificate
