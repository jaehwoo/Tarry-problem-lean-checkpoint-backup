import PaperILean.TensorContractionBounds
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

noncomputable section
namespace PaperII.RankTwo

open PaperI

/-- Entries of the derivative tensors in ordinary orthonormal coordinates. -/
def quadraticEntry (Q : SymmetricTensor 2) (i j : Fin 3) : ℝ :=
  tensorCoordinates Q.val ![i,j]

def cubicEntry (C : SymmetricTensor 3) (i j k : Fin 3) : ℝ :=
  tensorCoordinates C.val ![i,j,k]

def triangularPart (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, α, β; 0, 0, γ; 0, 0, 0]

def quadraticMatrix (Q : SymmetricTensor 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  quadraticEntry Q

def cubicGram (C : SymmetricTensor 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ k : Fin 3, ∑ l : Fin 3, cubicEntry C i k l * cubicEntry C j k l

def jetMoment (Q : SymmetricTensor 2) (C : SymmetricTensor 3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • (quadraticMatrix Q * quadraticMatrix Q) + (3 : ℝ) • cubicGram C

/-- The cubic tensor equation in the three basis vectors, with one insertion in each slot. -/
def cubicAction (C : SymmetricTensor 3) (N : Matrix (Fin 3) (Fin 3) ℝ)
    (i j k : Fin 3) : ℝ :=
  (∑ l : Fin 3, N l i * cubicEntry C l j k) +
    (∑ l : Fin 3, N l j * cubicEntry C i l k) +
      (∑ l : Fin 3, N l k * cubicEntry C i j l)

/-- The quadratic tensor equation in the two basis vectors. -/
def quadraticAction (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (N : Matrix (Fin 3) (Fin 3) ℝ) (h : PhysicalSpace) (i j : Fin 3) : ℝ :=
  (∑ l : Fin 3, h l * cubicEntry C l i j) +
    (N.transpose * quadraticMatrix Q + quadraticMatrix Q * N) i j

def coordinateVector (i : Fin 3) : PhysicalSpace := Pi.single i 1

private theorem quadratic_symmetric (Q : SymmetricTensor 2) (i j : Fin 3) :
    quadraticEntry Q i j = quadraticEntry Q j i := by
  have hs := symmetricTensor_perm Q (fun l : Fin 2 => coordinateVector (![j,i] l))
    (Equiv.swap 0 1)
  rw [show (fun l : Fin 2 => coordinateVector (![j,i] l)) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) =
      (fun l : Fin 2 => coordinateVector (![i,j] l)) by
    funext l
    fin_cases l <;> simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]] at hs
  exact hs

private theorem cubic_swap_first (C : SymmetricTensor 3) (i j k : Fin 3) :
    cubicEntry C i j k = cubicEntry C j i k := by
  have hs := symmetricTensor_perm C (fun l : Fin 3 => coordinateVector (![j,i,k] l))
    (Equiv.swap 0 1)
  rw [show (fun l : Fin 3 => coordinateVector (![j,i,k] l)) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) =
      (fun l : Fin 3 => coordinateVector (![i,j,k] l)) by
    funext l
    fin_cases l
    · simp
    · simp
    · have hs' : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      change coordinateVector (![j,i,k] (Equiv.swap (0 : Fin 3) 1 2)) = coordinateVector k
      rw [hs']
      rfl] at hs
  exact hs

private theorem cubic_swap_last (C : SymmetricTensor 3) (i j k : Fin 3) :
    cubicEntry C i j k = cubicEntry C i k j := by
  have hs := symmetricTensor_perm C (fun l : Fin 3 => coordinateVector (![i,k,j] l))
    (Equiv.swap 1 2)
  rw [show (fun l : Fin 3 => coordinateVector (![i,k,j] l)) ∘ ⇑(Equiv.swap (1 : Fin 3) 2) =
      (fun l : Fin 3 => coordinateVector (![i,j,k] l)) by
    funext l
    fin_cases l
    · have hs' : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      change coordinateVector (![i,k,j] (Equiv.swap (1 : Fin 3) 2 0)) = coordinateVector i
      rw [hs']
      rfl
    · simp
    · simp] at hs
  exact hs

private theorem cubic_sort_first (C : SymmetricTensor 3) (i j k : Fin 3) (_h : j < i) :
    cubicEntry C i j k = cubicEntry C j i k := cubic_swap_first C i j k

private theorem cubic_sort_last (C : SymmetricTensor 3) (i j k : Fin 3) (_h : k < j) :
    cubicEntry C i j k = cubicEntry C i k j := cubic_swap_last C i j k

private theorem cubic_gap (C : SymmetricTensor 3)
    (h000 : cubicEntry C 0 0 0 = 0) (h001 : cubicEntry C 0 0 1 = 0)
    (h002 : cubicEntry C 0 0 2 = 0) (h011 : cubicEntry C 0 1 1 = 0)
    (h012 : cubicEntry C 0 1 2 = 0) (h111 : cubicEntry C 1 1 1 = 0) :
    3 * (cubicGram C 2 2 - cubicGram C 0 0) - tensorHSNorm C.val ^ 2 =
      2 * cubicEntry C 2 2 2 ^ 2 + 3 * cubicEntry C 1 2 2 ^ 2 := by
  rw [tensorHSNorm_sq]
  let e := (tensorWordHeadTailEquiv 2).trans
    (Equiv.prodCongr (Equiv.refl (Fin 3)) (finTwoArrowEquiv (Fin 3)))
  have hsum := e.symm.sum_comp (fun a => (tensorCoordinates C.val a) ^ 2)
  rw [← hsum]
  have htuple (i j k : Fin 3) : e.symm (i,(j,k)) = ![i,j,k] := by
    funext l
    fin_cases l <;> rfl
  have hc (i j k : Fin 3) : tensorCoordinates C.val ![i,j,k] = cubicEntry C i j k := rfl
  simp only [cubicGram, Fintype.sum_prod_type, htuple, hc, Fin.sum_univ_three]
  simp (disch := decide) only [cubic_sort_first, cubic_sort_last, h000, h001, h002, h011, h012,
    h111]
  ring

/-- Paper II, II318–328. The statement uses the two original tensor equations,
with no division by the free cubic coordinate and the full ordered-component norm. -/
theorem rank_two_triangular_coordinate_part (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (h : PhysicalSpace) (α β γ : ℝ) (ha : α ≠ 0) (hg : γ ≠ 0)
    (hC : ∀ i j k, cubicAction C (triangularPart α β γ) i j k = 0)
    (hQ : ∀ i j, quadraticAction Q C (triangularPart α β γ) h i j = 0) :
    quadraticEntry Q 0 0 = 0 ∧ quadraticEntry Q 0 1 = 0 ∧
      jetMoment Q C 2 2 - jetMoment Q C 0 0 ≥ tensorHSNorm C.val ^ 2 := by
  have h000 := hC 0 0 1
  have h001 := hC 0 0 2
  have h011 := hC 1 1 1
  have h002 := hC 0 1 2
  have h012 := hC 0 2 2
  have h111 := hC 1 1 2
  have h112 := hC 1 2 2
  simp (disch := decide) [cubicAction, triangularPart, Fin.sum_univ_three, cubic_sort_first,
    cubic_sort_last] at h000 h001 h011 h002 h012 h111 h112
  have hz000 : cubicEntry C 0 0 0 = 0 := h000.resolve_left ha
  have hz001 : cubicEntry C 0 0 1 = 0 := by
    rw [hz000, mul_zero, zero_add] at h001
    exact (mul_eq_zero.mp h001).resolve_left hg
  have hz011 : cubicEntry C 0 1 1 = 0 := by
    have hp : α * cubicEntry C 0 1 1 = 0 := by linarith only [h011]
    exact (mul_eq_zero.mp hp).resolve_left ha
  have hz002 : cubicEntry C 0 0 2 = 0 := by
    have hp : α * cubicEntry C 0 0 2 = 0 := by
      rw [hz001, hz011] at h002
      linarith only [h002]
    exact (mul_eq_zero.mp hp).resolve_left ha
  have hz012 : cubicEntry C 0 1 2 = 0 := by
    have hp : γ * cubicEntry C 0 1 2 = 0 := by
      rw [hz002] at h012
      linarith only [h012]
    exact (mul_eq_zero.mp hp).resolve_left hg
  have hz111 : cubicEntry C 1 1 1 = 0 := by
    have hp : γ * cubicEntry C 1 1 1 = 0 := by
      rw [hz011, hz012] at h111
      linarith only [h111]
    exact (mul_eq_zero.mp hp).resolve_left hg
  have hmix : α * cubicEntry C 0 2 2 + 2 * γ * cubicEntry C 1 1 2 = 0 := by
    rw [hz012] at h112
    linarith only [h112]
  have hq00 := hQ 0 1
  have hq01 := hQ 0 2
  have hq11 := hQ 1 1
  simp (disch := decide) [quadraticAction, triangularPart, quadraticMatrix, Matrix.mul_apply,
    Fin.sum_univ_three, cubic_sort_first, cubic_sort_last, hz001, hz002, hz011, hz012, hz111,
    quadratic_symmetric Q 1 0] at hq00 hq01 hq11
  have hQ00 : quadraticEntry Q 0 0 = 0 := hq00.resolve_right ha
  have hQ01 : quadraticEntry Q 0 1 = 0 := by
    rw [hQ00, zero_mul, zero_add] at hq01
    have hp : α * γ * quadraticEntry Q 0 1 = 0 := by
      nlinarith only [congrArg (γ * ·) hq11, congrArg (α * ·) hq01, congrArg (h 2 * ·) hmix]
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero ha hg)
  have hquad : (quadraticMatrix Q * quadraticMatrix Q) 2 2 -
      (quadraticMatrix Q * quadraticMatrix Q) 0 0 =
        quadraticEntry Q 1 2 ^ 2 + quadraticEntry Q 2 2 ^ 2 := by
    simp [quadraticMatrix, Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ01,
      quadratic_symmetric Q 2 0, quadratic_symmetric Q 2 1]
    ring
  have hgap := cubic_gap C hz000 hz001 hz002 hz011 hz012 hz111
  refine ⟨hQ00, hQ01, ?_⟩
  change 2 * (quadraticMatrix Q * quadraticMatrix Q) 2 2 + 3 * cubicGram C 2 2 -
    (2 * (quadraticMatrix Q * quadraticMatrix Q) 0 0 + 3 * cubicGram C 0 0) ≥ _
  nlinarith only [hquad, hgap, sq_nonneg (quadraticEntry Q 1 2), sq_nonneg (quadraticEntry Q 2 2),
    sq_nonneg (cubicEntry C 2 2 2), sq_nonneg (cubicEntry C 1 2 2)]

private theorem sum_coordinate_vectors (v : PhysicalSpace) :
    (∑ i : Fin 3, v i • coordinateVector i) = v := by
  funext i
  simp [coordinateVector, Pi.single_apply]

private theorem tensor_apply_update_coordinate_sum {n : ℕ} (T : TensorSpace n)
    (v : Fin n → PhysicalSpace) (i : Fin n) (w : PhysicalSpace) :
    T (Function.update v i w) =
      ∑ j : Fin 3, w j * T (Function.update v i (coordinateVector j)) := by
  conv_lhs => rw [← sum_coordinate_vectors w]
  change T.toMultilinearMap (Function.update v i (∑ j : Fin 3, w j • coordinateVector j)) = _
  rw [T.toMultilinearMap.map_update_sum]
  simp [T.map_update_smul, smul_eq_mul]

private theorem matrix_coordinateVector (N : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    N *ᵥ coordinateVector i = N.transpose i :=
  Matrix.mulVec_single_one N i

private theorem cubic_insertions_basis (N : Matrix (Fin 3) (Fin 3) ℝ) (C : SymmetricTensor 3)
    (i j k : Fin 3) :
    (∑ l : Fin 3, C.val (Function.update (coordinateVector ∘ ![i,j,k]) l
      (N *ᵥ (coordinateVector ∘ ![i,j,k]) l))) = cubicAction C N i j k := by
  have hu (i j k x : Fin 3) :
      Function.update (coordinateVector ∘ ![i,j,k]) 0 (coordinateVector x) =
      coordinateVector ∘ ![x,j,k] := by
    funext l; fin_cases l <;> rfl
  have hv (i j k x : Fin 3) :
      Function.update (coordinateVector ∘ ![i,j,k]) 1 (coordinateVector x) =
      coordinateVector ∘ ![i,x,k] := by
    funext l; fin_cases l <;> rfl
  have hw (i j k x : Fin 3) :
      Function.update (coordinateVector ∘ ![i,j,k]) 2 (coordinateVector x) =
      coordinateVector ∘ ![i,j,x] := by
    funext l; fin_cases l <;> rfl
  rw [Fin.sum_univ_three, tensor_apply_update_coordinate_sum, tensor_apply_update_coordinate_sum,
    tensor_apply_update_coordinate_sum]
  simp only [hu, hv, hw, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, matrix_coordinateVector, Matrix.transpose_apply,
    cubicAction]
  rfl

private theorem cubic_contraction_basis (C : SymmetricTensor 3) (h : PhysicalSpace) (i j : Fin 3) :
    C.val ![h,coordinateVector i,coordinateVector j] = ∑ k : Fin 3, h k * cubicEntry C k i j := by
  have hupdate :
      Function.update (coordinateVector ∘ ![0,i,j]) 0 h = ![h,coordinateVector i,coordinateVector j] := by
    funext l; fin_cases l <;> rfl
  have hword (k : Fin 3) :
      Function.update (coordinateVector ∘ ![0,i,j]) 0 (coordinateVector k) =
        coordinateVector ∘ ![k,i,j] := by
    funext l; fin_cases l <;> rfl
  rw [← hupdate, tensor_apply_update_coordinate_sum]
  simp only [hword]
  rfl

/-- Paper II, II318–328. The original $L_N C$ equation is the sum of
insertions in the actual trilinear tensor. The quadratic equation retains
its actual contraction by the translation vector and matrix products. -/
theorem rank_two_triangular_linear_part (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (h : PhysicalSpace) (α β γ : ℝ) (ha : α ≠ 0) (hg : γ ≠ 0)
    (hC : ∀ v : Fin 3 → PhysicalSpace,
      (∑ l : Fin 3, C.val (Function.update v l ((triangularPart α β γ) *ᵥ v l))) = 0)
    (hQ : ∀ i j : Fin 3, C.val ![h,coordinateVector i,coordinateVector j] +
      ((triangularPart α β γ).transpose * quadraticMatrix Q +
        quadraticMatrix Q * triangularPart α β γ) i j = 0) :
    quadraticEntry Q 0 0 = 0 ∧ quadraticEntry Q 0 1 = 0 ∧
      jetMoment Q C 2 2 - jetMoment Q C 0 0 ≥ tensorHSNorm C.val ^ 2 := by
  apply rank_two_triangular_coordinate_part Q C h α β γ ha hg
  · intro i j k
    rw [← cubic_insertions_basis]
    exact hC _
  · intro i j
    rw [quadraticAction, ← cubic_contraction_basis]
    exact hQ i j

end PaperII.RankTwo
