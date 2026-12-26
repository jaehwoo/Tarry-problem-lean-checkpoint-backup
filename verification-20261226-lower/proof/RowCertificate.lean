import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

namespace PaperI.IntegerRows
open Matrix
abbrev Vec := List ℤ
abbrev Sparse (n : ℕ) := List (Fin n × ℤ)

def vadd : Vec → Vec → Vec
 | [], b => b
 | x::a, [] => x::a
 | x::a, y::b => (x+y)::vadd a b

def times (z : ℤ) (v : Vec) : Vec := v.map (z * ·)

theorem get_add (a b : Vec) (j : ℕ) :
    (vadd a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  induction a generalizing b j with
  | nil => simp [vadd]
  | cons a as ih =>
    cases b with
    | nil => simp [vadd]
    | cons b bs => cases j with
      | zero => rfl
      | succ j => exact ih bs j

theorem get_times (z : ℤ) (a : Vec) (j : ℕ) :
    (times z a).getD j 0 = z * a.getD j 0 := by
  simpa only [mul_zero, times] using
    (List.getD_map (l := a) (d := 0) (n := j) (fun b => z*b))

variable {n : ℕ}

def load (x : List Vec) (i : Fin n) := x.getD i.val []
def mat (x : List Vec) : Matrix (Fin n) (Fin n) ℤ := fun i j => (load x i).getD j.val 0

def timesRows (U : List Vec) : Sparse n → Vec
 | [] => []
 | (i,z)::r => vadd (times z (load U i)) (timesRows U r)

def entry (j : Fin n) : Sparse n → ℤ
 | [] => 0
 | (i,z)::r => (if i = j then z else 0) + entry j r

theorem row_spec (U : List Vec) (a : Sparse n) (j : Fin n) :
    (timesRows U a).getD j.val 0 = ∑ i : Fin n, entry i a * (mat U : Matrix (Fin n) _ _) i j := by
  induction a with
  | nil => simp [timesRows, entry]
  | cons p rest ih =>
    rcases p with ⟨k,z⟩
    simp only [timesRows, get_add, get_times, ih, entry, add_mul, Finset.sum_add_distrib]
    congr 1
    symm
    rw [Finset.sum_eq_single k]
    · simp [mat]
    · intro i _ hik
      simp [Ne.symm hik]
    · intro h
      exact (h (Finset.mem_univ _)).elim

theorem lower {a : Sparse n} (i j : Fin n)
    (h : a.all (fun p => decide (p.1.val ≤ i.val)) = true) (hij : i < j) : entry j a = 0 := by
  induction a with
  | nil => rfl
  | cons p atail ih =>
    rcases p with ⟨k,z⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k ≠ j := ne_of_lt (lt_of_le_of_lt (show k ≤ i from h.1) hij)
    simp [entry, hk, ih h.2]

theorem upper (a : Vec) (i j : ℕ)
    (h : (a.take i).all (· == 0) = true) (hij : j < i) : a.getD j 0 = 0 := by
  induction a generalizing i j with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      cases j with
      | zero => exact h.1
      | succ j => exact ih i j h.2 (Nat.lt_of_succ_lt_succ hij)

def product (a : Fin n → ℤ) : ℤ := ((List.finRange n).map a).prod

theorem scaled_lu (A U : List Vec) (L : Fin n → Sparse n) (d : Fin n → ℤ) (p : ℤ)
    (hL : ∀ i, (L i).all (fun z => decide (z.1.val ≤ i.val)) = true)
    (hU : ∀ i : Fin n, ((load U i).take i.val).all (· == 0) = true)
    (h : ∀ i, times (d i) (load A i) = timesRows U (L i))
    (hn : product d ≠ 0)
    (hp : product d * p = product (fun i => entry i (L i)) *
      product (fun i : Fin n => (load U i).getD i.val 0)) :
    (mat A : Matrix (Fin n) _ _).det = p := by
  let l : Matrix (Fin n) (Fin n) ℤ := fun i j => entry j (L i)
  have hl : l.BlockTriangular OrderDual.toDual := fun i j hij => lower i j (hL i) hij
  have hu : (mat U : Matrix (Fin n) _ _).BlockTriangular id :=
    fun i j hij => upper _ _ _ (hU i) hij
  have he : Matrix.diagonal d * mat A = l * mat U := by
    funext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have q := congrArg (fun xs : Vec => xs.getD j.val 0) (h i)
    simpa only [get_times, row_spec, mat, l] using q
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul,
    Matrix.det_of_lowerTriangular _ hl, Matrix.det_of_upperTriangular hu] at hd
  simp only [product, ← Fin.prod_univ_def] at hn hp
  exact mul_left_cancel₀ hn (hd.trans hp.symm)

#print axioms scaled_lu
end PaperI.IntegerRows
