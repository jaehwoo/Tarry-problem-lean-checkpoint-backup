import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace PaperI.FiniteSlopes.DetCertificate

open Polynomial

abbrev Coeffs := List ℤ

noncomputable def decode : Coeffs → ℤ[X]
  | [] => 0
  | a :: rest => C a + X * decode rest

theorem decode_singleton (a : ℤ) : decode [a] = C a := by simp [decode]

noncomputable def add : Coeffs → Coeffs → Coeffs
  | [], right => right
  | left, [] => left
  | a :: left, b :: right => (a + b) :: add left right

noncomputable def scale (a : ℤ) : Coeffs → Coeffs := List.map (a * ·)

noncomputable def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | _ :: _, [] => []
  | a :: left, b :: right => add (scale a (b :: right)) (0 :: mul left (b :: right))

noncomputable def same : Coeffs → Coeffs → Bool
  | [], right => right.all (· == 0)
  | a :: left, [] => (a :: left).all (· == 0)
  | a :: left, b :: right => (a == b) && same left right

theorem decode_add (a b : Coeffs) : decode (add a b) = decode a + decode b := by
  induction a generalizing b with
  | nil => simp [add, decode]
  | cons a rest ih =>
    cases b with
    | nil => simp [add, decode]
    | cons b bs =>
      simp only [add, decode, ih, map_add, mul_add]
      ac_rfl

theorem decode_scale (c : ℤ) (a : Coeffs) : decode (scale c a) = C c * decode a := by
  induction a with
  | nil => simp [scale, decode]
  | cons a rest ih =>
    simp only [scale, List.map_cons, decode, map_mul, mul_add] at *
    rw [ih]
    ac_rfl

theorem decode_mul (a b : Coeffs) : decode (mul a b) = decode a * decode b := by
  induction a with
  | nil => simp [mul, decode]
  | cons a rest ih =>
    cases b with
    | nil => simp [mul, decode]
    | cons b bs =>
      simp only [mul, decode_add, decode_scale, decode, map_zero, zero_add, ih, add_mul]
      ac_rfl

private theorem all_zero_sound {a : Coeffs} (h : a.all (· == 0) = true) :
    decode a = 0 := by
  induction a with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [decode, h.1, ih h.2]

theorem same_sound {a b : Coeffs} (h : same a b = true) : decode a = decode b := by
  induction a generalizing b with
  | nil => exact (all_zero_sound h).symm
  | cons a left ih =>
    cases b with
    | nil => exact all_zero_sound h
    | cons b right =>
      simp only [same, Bool.and_eq_true, beq_iff_eq] at h
      simp only [decode, h.1, ih h.2]

theorem same_nil (a : Coeffs) : same a [] = a.all (· == 0) := by cases a <;> rfl

noncomputable def coeffMul (a b : Coeffs) (i : ℕ) : ℤ :=
  ((List.finRange (i + 1)).map fun j => a.getD j.val 0 * b.getD (i - j.val) 0).sum

noncomputable def sum (xs : List Coeffs) := xs.foldr add []

theorem decode_sum (xs : List Coeffs) : decode (sum xs) = (xs.map decode).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simpa only [sum, List.foldr_cons, List.map_cons, List.sum_cons, decode_add] using
      congrArg (decode a + ·) ih

noncomputable def prod (xs : List Coeffs) := xs.foldr mul [1]

theorem decode_prod (xs : List Coeffs) : decode (prod xs) = (xs.map decode).prod := by
  induction xs with
  | nil => simp [prod, decode]
  | cons a as ih =>
    simpa only [prod, List.foldr_cons, List.map_cons, List.prod_cons, decode_mul] using
      congrArg (decode a * ·) ih

theorem prod_cons (a : Coeffs) (as : List Coeffs) :
    decode (prod (a :: as)) = decode a * decode (prod as) := by
  simp [decode_prod]

theorem prod_nil : decode (prod []) = 1 := by simp [prod, decode]

theorem prod_decode_congr_perm {xs ys : List Coeffs} (h : xs.Perm ys) :
    decode (prod xs) = decode (prod ys) := by
  rw [decode_prod, decode_prod]
  exact List.Perm.prod_eq (h.map _)

theorem prod_decode_append (xs ys : List Coeffs) :
    decode (prod (xs ++ ys)) = decode (prod xs) * decode (prod ys) := by
  simp [decode_prod, List.prod_append]

theorem prod_constants (xs : List ℤ) :
    decode (prod (xs.map fun v => [v])) = C xs.prod := by
  induction xs with
  | nil => simp [prod_nil]
  | cons h t ih => simp [prod_cons, decode_singleton, ih]

theorem decode_cons_get (a : Coeffs) (i : ℕ) :
    (decode a).coeff i = a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [decode]
  | cons a rest ih =>
    cases i with
    | zero => simp [decode, List.getD]
    | succ i =>
      rw [decode, coeff_add, coeff_C, if_neg (Nat.succ_ne_zero i), coeff_X_mul, zero_add, ih]
      rfl

theorem decode_coeffMul (a b : Coeffs) (i : ℕ) :
    (decode a * decode b).coeff i = coeffMul a b i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [decode_cons_get, coeffMul]
  rw [Finset.sum_range, Fin.sum_univ_def]

theorem decode_eq_of_trimmed_coeffs (a b : Coeffs) (n : ℕ) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (h : ∀ i : Fin n, a.getD i.val 0 = b.getD i.val 0) : decode a = decode b := by
  ext i
  simp only [decode_cons_get]
  by_cases hi : i < n
  · exact h ⟨i, hi⟩
  · have hi' : n ≤ i := Nat.le_of_not_gt hi
    rw [List.getD_eq_default _ _ (ha.trans hi'), List.getD_eq_default _ _ (hb.trans hi')]

theorem same_false_nonzero (coeffs : Coeffs) (test : same coeffs [] = false) :
    decode coeffs ≠ 0 := by
  induction coeffs with
  | nil => simp [same] at test
  | cons a rest ih =>
    intro hz
    have hz0 := congrArg (fun p : ℤ[X] => p.eval 0) hz
    have ea : a = 0 := by simpa [decode] using hz0
    have hrest : same rest [] = false := by
      simpa only [same_nil, ea, List.all_cons, beq_self_eq_true, Bool.true_and] using test
    have hrz : decode rest = 0 := by
      simpa [decode, ea, mul_eq_zero] using hz
    exact ih hrest hrz

lemma mul_eq_decode_of_checked_coeffs (a b c : Coeffs) (n : ℕ)
    (h : ∀ i : Fin n, coeffMul a b i = c.getD i.val 0)
    (hbound : a.length + b.length ≤ n + 1) (hc : c.length ≤ n) :
    decode a * decode b = decode c := by
  ext i
  rw [decode_coeffMul, decode_cons_get]
  by_cases hi : i < n
  · exact h ⟨i, hi⟩
  · have hi' : n ≤ i := Nat.le_of_not_gt hi
    rw [List.getD_eq_default _ _ (hc.trans hi')]
    unfold coeffMul
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    by_cases hj' : a.length ≤ j.val
    · rw [List.getD_eq_default _ _ hj', zero_mul]
    · have hk : b.length ≤ i - j.val := by omega
      rw [List.getD_eq_default _ _ hk, mul_zero]

noncomputable def diagProd {n : ℕ} (a : Fin n → Coeffs) : Coeffs :=
  prod ((List.finRange n).map a)

lemma decode_diagProd_eq_of_checked_factors {n : ℕ} (a : Fin n → Coeffs) (xs : List Coeffs)
    (h : (List.finRange n).map a = xs) : decode (diagProd a) = decode (prod xs) := by
  simp only [diagProd, h]

theorem decode_diagProd {n : ℕ} (a : Fin n → Coeffs) :
    decode (diagProd a) = ∏ i, decode (a i) := by
  simp [diagProd, decode_prod, List.map_map, Function.comp_def, Fin.prod_univ_def]

abbrev Table (n : ℕ) := Fin n → Fin n → Coeffs

noncomputable def matrix {n : ℕ} (data : Table n) : Matrix (Fin n) (Fin n) ℤ[X] :=
  fun i j => decode (data i j)

noncomputable def swaps {n : ℕ} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | (i, j) :: rest => Equiv.swap i j * swaps rest

noncomputable def swapSign {n : ℕ} : List (Fin n × Fin n) → ℤ
  | [] => 1
  | (i, j) :: rest => (if i = j then 1 else -1) * swapSign rest

noncomputable def swapAction {n : ℕ} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

theorem swapAction_eq {n : ℕ} (i j k : Fin n) : swapAction i j k = Equiv.swap i j k := by
  simp [swapAction, Equiv.swap_apply_def]

noncomputable def permAction {n : ℕ} (ls : List (Fin n × Fin n)) (k : Fin n) : Fin n :=
  ls.foldr (fun p i => swapAction p.1 p.2 i) k

theorem permAction_eq {n : ℕ} (ls : List (Fin n × Fin n)) (k : Fin n) :
    permAction ls k = swaps ls k := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rcases p with ⟨i,j⟩
    change swapAction i j (permAction ls k) = _
    rw [ih, swapAction_eq]
    rfl

theorem swaps_sign {n : ℕ} (ls : List (Fin n × Fin n)) :
    (↑(Equiv.Perm.sign (swaps ls)) : ℤ) = swapSign ls := by
  induction ls with
  | nil => simp [swaps, swapSign]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    by_cases h : i = j <;> simp [swaps, swapSign, Equiv.Perm.sign_swap', h, ih]

noncomputable def table {n : ℕ} (xs : List (List Coeffs)) : Table n :=
  fun i j => (xs.getD i.val []).getD j.val []

noncomputable def vector {n : ℕ} (xs : List Coeffs) (i : Fin n) : Coeffs := xs.getD i.val []

abbrev SparseRow (n : ℕ) := List (Fin n × Coeffs)

noncomputable def sparseEntry {n : ℕ} (a : SparseRow n) (i : Fin n) : Coeffs :=
  sum (a.map fun (k, p) => if k = i then p else [])

noncomputable def sparseDot {n : ℕ} (a : SparseRow n) (b : Fin n → Coeffs) : Coeffs :=
  sum (a.map fun (k, p) => mul p (b k))

theorem decode_sparseDot {n : ℕ} (a : SparseRow n) (b : Fin n → Coeffs) :
    decode (sparseDot a b) = ∑ i, decode (sparseEntry a i) * decode (b i) := by
  induction a with
  | nil => simp [sparseDot, sparseEntry, sum, decode]
  | cons pair rest ih =>
    rcases pair with ⟨k, p⟩
    simp only [sparseDot, sparseEntry, List.map_cons, sum, List.foldr_cons, decode_add,
      decode_mul] at *
    rw [ih]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    symm
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Ne.symm hik, decode]
    · intro h
      exact (h (Finset.mem_univ _)).elim

theorem det_of_scaled_LU_algebraic {n : ℕ} (A U : Table n) (L : Fin n → SparseRow n) (factor : Coeffs)
    (a : Fin n → Coeffs) (rs cs : List (Fin n × Fin n))
    (ha : same (diagProd a) [] = false)
    (hl : ∀ i j, i < j → same (sparseEntry (L i) j) [] = true)
    (hu : ∀ i j, j < i → same (U i j) [] = true)
    (hentries : ∀ i j,
      same (mul (a i) (A (permAction rs i) (permAction cs j)))
        (sparseDot (L i) (fun k => U k j)) = true)
    (hprod : decode (diagProd a) * C (swapSign rs * swapSign cs) * decode factor =
      decode (diagProd (fun i => sparseEntry (L i) i)) * decode (diagProd (fun i => U i i))) :
    (matrix A).det = decode factor := by
  let lower : Table n := fun i => sparseEntry (L i)
  have hl' : (matrix lower).BlockTriangular OrderDual.toDual := fun i j hij => same_sound (hl i j hij)
  have hu' : (matrix U).BlockTriangular id := fun i j hij => same_sound (hu i j hij)
  have heq : Matrix.diagonal (fun i => decode (a i)) *
      ((matrix A).submatrix (swaps rs) (swaps cs)) =
      matrix lower * matrix U := by
    funext i j
    rw [Matrix.diagonal_mul]
    simpa only [Matrix.submatrix_apply, Matrix.mul_apply, matrix, lower, decode_mul, permAction_eq,
      decode_sparseDot] using same_sound (hentries i j)
  have hd := congrArg Matrix.det heq
  have hperm : ((matrix A).submatrix (swaps rs) (swaps cs)).det =
      C (swapSign rs * swapSign cs) * (matrix A).det := by
    rw [show (matrix A).submatrix (swaps rs) (swaps cs) =
      ((matrix A).submatrix (⇑(swaps rs)) id).submatrix id (⇑(swaps cs)) by rfl]
    rw [Matrix.det_permute', Matrix.det_permute, map_mul, ← swaps_sign rs, ← swaps_sign cs]
    ac_rfl
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_of_lowerTriangular _ hl',
    Matrix.det_of_upperTriangular hu', hperm] at hd
  have hprod' := hprod
  simp only [decode_diagProd, mul_assoc] at hprod'
  have hsign : C (swapSign rs * swapSign cs) ≠ 0 := by
    rw [← swaps_sign rs, ← swaps_sign cs, C_ne_zero]
    exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have ha' := same_false_nonzero _ ha
  rw [decode_diagProd] at ha'
  exact mul_left_cancel₀ hsign (mul_left_cancel₀ ha' (hd.trans hprod'.symm))

theorem det_of_scaled_LU {n : ℕ} (A U : Table n) (L : Fin n → SparseRow n)
    (factor : Coeffs) (a : Fin n → Coeffs) (rs cs : List (Fin n × Fin n))
    (ha : same (diagProd a) [] = false)
    (hl : ∀ i j, i < j → same (sparseEntry (L i) j) [] = true)
    (hu : ∀ i j, j < i → same (U i j) [] = true)
    (hentries : ∀ i j,
      same (mul (a i) (A (permAction rs i) (permAction cs j)))
        (sparseDot (L i) (fun k => U k j)) = true)
    (hprod : same (mul (diagProd a) (scale (swapSign rs * swapSign cs) factor))
      (mul (diagProd (fun i => sparseEntry (L i) i)) (diagProd (fun i => U i i))) = true) :
    (matrix A).det = decode factor := by
  refine det_of_scaled_LU_algebraic A U L factor a rs cs ha hl hu hentries ?_
  simpa only [decode_mul, decode_scale, mul_assoc] using same_sound hprod

end PaperI.FiniteSlopes.DetCertificate
