import PaperILean.PaperIISmallCubic
import PaperILean.TensorOrthogonalInvariance
import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix PaperI PaperII.RankTwo PaperII.SmallCubic
open scoped Matrix Matrix.L2OpNorm BigOperators

noncomputable section
namespace PaperII.CubicComplement

private theorem vectorSquare_nonneg (v : Vec) : 0 ≤ vectorSquare v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem matrixSquare_nonneg (M : Mat) : 0 ≤ matrixSquare M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem vectorSquare_pos {v : Vec} (hv : v ≠ 0) : 0 < vectorSquare v := by
  have hh : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hh
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

private theorem vectorSquare_eq_norm (v : Vec) : vectorSquare v = physicalEuclideanNorm v ^ 2 :=
  (coordinateL2Norm_sq v).symm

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

private theorem contraction_symmetric (C : SymmetricTensor 3) (a : Vec) (i j : Fin 3) :
    contraction C a i j = contraction C a j i := by
  simp only [contraction]
  exact Finset.sum_congr rfl fun k _ => by rw [cubic_swap_last C k i j]

private theorem cubicAction_rankOne (C : SymmetricTensor 3) (a ν : Vec) (i j k : Fin 3) :
    cubicAction C (rankOne a ν) i j k =
      ν i * contraction C a j k + ν j * contraction C a i k + ν k * contraction C a i j := by
  unfold cubicAction rankOne contraction
  simp only [Finset.mul_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro l _
      ring
    · apply Finset.sum_congr rfl
      intro l _
      rw [cubic_swap_first C i l k]
      ring
  · apply Finset.sum_congr rfl
    intro l _
    rw [cubic_swap_last C i j l, cubic_swap_first C i l j]
    ring

private theorem contraction_vanish (C : SymmetricTensor 3) (a ν : Vec) (hn : ν ≠ 0)
    (hc : ∀ i j k, cubicAction C (rankOne a ν) i j k = 0) : contraction C a = 0 := by
  have hex : ∃ k, ν k ≠ 0 := by
    by_contra! hex
    exact hn (funext hex)
  obtain ⟨k, hk⟩ := hex
  have h₀ := hc k k k
  simp only [cubicAction_rankOne] at h₀
  have hkk : contraction C a k k = 0 := by
    apply (mul_eq_zero.mp (show ν k * contraction C a k k = 0 by linarith only [h₀])).resolve_left hk
  have hik (i : Fin 3) : contraction C a i k = 0 := by
    have hh := hc i k k
    rw [cubicAction_rankOne, hkk, mul_zero, zero_add] at hh
    apply (mul_eq_zero.mp (show ν k * contraction C a i k = 0 by linarith only [hh])).resolve_left hk
  ext i j
  change contraction C a i j = 0
  have hh := hc i j k
  rw [cubicAction_rankOne, hik j, hik i, mul_zero, mul_zero, zero_add, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left hk

private theorem full_cubic_square (C : SymmetricTensor 3) :
    tensorHSNorm C.val ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (cubicEntry C k i j)^2 := by
  rw [tensorHSNorm_sq_split]
  let e := finTwoArrowEquiv (Fin 3)
  have he := e.symm.sum_comp (fun a => ∑ k : Fin 3, (tensorCoordinates C.val (Fin.cons k a))^2)
  rw [← he, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rfl

private theorem dot_square (A : Mat) (hs : A.transpose = A) (h : Vec) :
    h ⬝ᵥ ((A * A) *ᵥ h) = vectorSquare (A *ᵥ h) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs]
  simp only [dotProduct, vectorSquare, pow_two]

private theorem cubic_gram_energy (C : SymmetricTensor 3) (h : Vec) :
    h ⬝ᵥ (cubicGram C *ᵥ h) = matrixSquare (contraction C h) := by
  have hentry (i : Fin 3) :
      (cubicGram C *ᵥ h) i = ∑ j : Fin 3, ∑ k : Fin 3,
        cubicEntry C i j k * contraction C h j k := by
    simp only [Matrix.mulVec, dotProduct, cubicGram, contraction,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [dotProduct, hentry, matrixSquare, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold contraction
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem moment_energy (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d h : Vec) :
    h ⬝ᵥ ((jetMoment Q C + diagonal d * diagonal d) *ᵥ h) =
      2 * vectorSquare (quadraticMatrix Q *ᵥ h) + 3 * matrixSquare (contraction C h) +
        vectorSquare (diagonal d *ᵥ h) := by
  have hsym : (quadraticMatrix Q).transpose = quadraticMatrix Q := by
    ext i j
    exact quadratic_symmetric Q j i
  rw [jetMoment, add_mulVec, add_mulVec, smul_mulVec_assoc, smul_mulVec_assoc,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dot_square (quadraticMatrix Q) hsym, cubic_gram_energy, dot_square (diagonal d) (diagonal_transpose _) h]
  rfl

private theorem rankOne_quadratic (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (a ν h : Vec) (hq : ∀ i j, quadraticAction Q C (rankOne a ν) h i j = 0) :
    2 * vectorSquare ν * vectorSquare (quadraticMatrix Q *ᵥ a) ≤ matrixSquare (contraction C h) := by
  let q := quadraticMatrix Q *ᵥ a
  have he (i j : Fin 3) : contraction C h i j = -(ν i * q j + q i * ν j) := by
    have hh := hq i j
    simp only [quadraticAction, contraction, rankOne, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, q, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul] at hh ⊢
    have hc : (∑ x : Fin 3, a x * ν i * quadraticMatrix Q x j) =
          ∑ x : Fin 3, ν i * (quadraticMatrix Q j x * a x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show quadraticMatrix Q x j = quadraticMatrix Q j x from quadratic_symmetric Q x j]
      ring
    have hd : (∑ x : Fin 3, quadraticMatrix Q i x * (a x * ν j)) =
          ∑ x : Fin 3, (quadraticMatrix Q i x * a x) * ν j := by
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hc, hd] at hh
    linarith only [hh]
  change 2 * vectorSquare ν * vectorSquare q ≤ matrixSquare (contraction C h)
  simp only [matrixSquare, vectorSquare, he, neg_sq, Fin.sum_univ_three]
  nlinarith only [sq_nonneg (ν 0 * q 0 + ν 1 * q 1 + ν 2 * q 2)]

private theorem shape_kernel (d u : Vec) (r s : ℝ)
    (h₀ : d 0 = r*d 1) (h₁ : d 1 = s*d 2) (hO : physicalSkew r s u = 0) :
    r*u 0 = 0 ∧ (r*s)*u 1 = 0 ∧ s*u 2 = 0 ∧
      normalLinear r s u = triangularPart (u 0) (u 1) (u 2) ∧
      diagonal d * normalLinear r s u = 0 := by
  have h12 : r*u 0 = 0 := congrFun (congrFun hO 0) 1
  have h13 : (r*s)*u 1 = 0 := congrFun (congrFun hO 0) 2
  have h23 : s*u 2 = 0 := congrFun (congrFun hO 1) 2
  have l12 : -r^2*u 0 = 0 := by linear_combination -r*h12
  have l13 : -(r*s)^2*u 1 = 0 := by linear_combination -(r*s)*h13
  have l23 : -s^2*u 2 = 0 := by linear_combination -s*h23
  have hn : normalLinear r s u = triangularPart (u 0) (u 1) (u 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalLinear, triangularPart, l12, l13, l23]
  refine ⟨h12,h13,h23,hn,?_⟩
  have t12 : d 0 * u 0 = 0 := by rw [h₀]; linear_combination d 1*h12
  have t13 : d 0 * u 1 = 0 := by rw [h₀,h₁]; linear_combination d 2*h13
  have t23 : d 1 * u 2 = 0 := by rw [h₁]; linear_combination d 2*h23
  rw [hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, triangularPart, t12, t13, t23]

private theorem rankOne_factors (α β γ : ℝ) (h : α = 0 ∨ γ = 0)
    (hn : triangularPart α β γ ≠ 0) :
    ∃ a ν : Vec, a ≠ 0 ∧ ν ≠ 0 ∧ triangularPart α β γ = rankOne a ν := by
  have split (a ν : Vec) (hh : triangularPart α β γ = rankOne a ν) :
      a ≠ 0 ∧ ν ≠ 0 := by
    constructor <;> intro he <;> apply hn <;>
      rw [hh,he] <;> ext i j <;> simp [rankOne]
  rcases h with h | h
  · let a : Vec := ![β,γ,0]
    let ν : Vec := ![0,0,1]
    have he : triangularPart α β γ = rankOne a ν := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [triangularPart, rankOne, a, ν, h]
    exact ⟨a,ν,(split a ν he).1,(split a ν he).2,he⟩
  · let a : Vec := ![1,0,0]
    let ν : Vec := ![0,α,β]
    have he : triangularPart α β γ = rankOne a ν := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [triangularPart, rankOne, a, ν, h]
    exact ⟨a,ν,(split a ν he).1,(split a ν he).2,he⟩

private theorem rankOne_stopped_left (d a ν : Vec) (hn : ν ≠ 0)
    (he : diagonal d * rankOne a ν = 0) : diagonal d *ᵥ a = 0 := by
  have hex : ∃ j, ν j ≠ 0 := by
    by_contra! hf
    exact hn (funext hf)
  obtain ⟨j, hj⟩ := hex
  funext i
  have hh := congrFun (congrFun he i) j
  change (diagonal d * rankOne a ν) i j = 0 at hh
  rw [Matrix.diagonal_mul] at hh
  change d i * (a i * ν j) = 0 at hh
  rw [← mul_assoc] at hh
  have hz : d i * a i = 0 := (mul_eq_zero.mp hh).resolve_right hj
  simpa only [Matrix.mulVec_diagonal] using hz

private theorem output_sub (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (a b : Vec × Vec)
    (hf : augmentedDifferential Q C d ell r s a = augmentedDifferential Q C d ell r s b) :
    kernelConditions Q C d ell r s (a.1-b.1) (a.2-b.2) := by
  have hn : normalLinear r s (a.2-b.2) = normalLinear r s a.2 - normalLinear r s b.2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalLinear] <;> ring
  have ho : physicalSkew r s (a.2-b.2) = 0 := by
    have hh := congrArg (fun v => v.2.2.2.2) hf
    change physicalSkew r s a.2 = physicalSkew r s b.2 at hh
    have hsub : physicalSkew r s (a.2-b.2) = physicalSkew r s a.2 - physicalSkew r s b.2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [physicalSkew] <;> ring
    rw [hsub,hh,sub_self]
  have hlin : quadraticMatrix Q *ᵥ (a.1-b.1) +
      (normalLinear r s (a.2-b.2)).transpose *ᵥ ell = 0 := by
    have hh := congrArg Prod.fst hf
    change quadraticMatrix Q *ᵥ a.1 + (normalLinear r s a.2).transpose *ᵥ ell =
      quadraticMatrix Q *ᵥ b.1 + (normalLinear r s b.2).transpose *ᵥ ell at hh
    rw [hn, transpose_sub, mulVec_sub, sub_mulVec]
    rw [sub_add_sub_comm, hh, sub_self]
  have hquad (i j : Fin 3) :
      quadraticAction Q C (normalLinear r s (a.2-b.2)) (a.1-b.1) i j = 0 := by
    have hh := congrFun (congrFun (congrArg (fun v => v.2.1) hf) i) j
    change quadraticAction Q C (normalLinear r s a.2) a.1 i j =
      quadraticAction Q C (normalLinear r s b.2) b.1 i j at hh
    rw [hn]
    simp only [quadraticAction, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply] at hh ⊢
    linarith only [hh]
  have hcubic (i j k : Fin 3) :
      cubicAction C (normalLinear r s (a.2-b.2)) i j k = 0 := by
    have hh := congrFun (congrFun (congrFun (congrArg (fun v => v.2.2.1) hf) i) j) k
    change cubicAction C (normalLinear r s a.2) i j k =
      cubicAction C (normalLinear r s b.2) i j k at hh
    rw [hn]
    simp only [cubicAction, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] at hh ⊢
    linarith only [hh]
  have htrans : diagonal d *ᵥ (a.1-b.1) = 0 := by
    have hh := congrArg (fun v => v.2.2.2.1) hf
    change diagonal d *ᵥ a.1 = diagonal d *ᵥ b.1 at hh
    rw [mulVec_sub, hh, sub_self]
  exact ⟨hlin,hquad,hcubic,htrans,ho⟩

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


private theorem coordinate_readout (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (input : Vec × Vec) :
    let v := literalAugmented Q C d ell r s input
    augmentedDifferential Q C d ell r s input =
      (v.1, v.2.1, (fun i j k => v.2.2.1 (coordinateVector ∘ ![i,j,k])), v.2.2.2) := by
  rcases input with ⟨h,u⟩
  have hquad :
      quadraticAction Q C (normalLinear r s u) h =
        (fun i j => C.val ![h,coordinateVector i,coordinateVector j] +
        ((normalLinear r s u).transpose * quadraticMatrix Q +
          quadraticMatrix Q * normalLinear r s u) i j) := by
    funext i j
    rw [quadraticAction, cubic_contraction_basis]
  have hcubic : cubicAction C (normalLinear r s u) =
      (fun i j k => ∑ l : Fin 3, C.val (Function.update (coordinateVector ∘ ![i,j,k]) l
        ((normalLinear r s u) *ᵥ (coordinateVector ∘ ![i,j,k]) l))) := by
    funext i j k
    exact (cubic_insertions_basis _ _ _ _ _).symm
  simp only [augmentedDifferential, literalAugmented, hquad, hcubic]


private theorem dot_square_self (v : Vec) : v ⬝ᵥ v = vectorSquare v := by
  simp only [dotProduct, vectorSquare, pow_two]

private theorem energy_error (A : Mat) (ε : ℝ) (hA : ‖A‖ ≤ ε) (h : Vec) :
    |h ⬝ᵥ (A *ᵥ h)| ≤ ε * vectorSquare h := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hA
  have hm : physicalEuclideanNorm (A *ᵥ h) ≤ ε * physicalEuclideanNorm h := by
    rw [physicalEuclideanNorm,physicalEuclideanNorm,coordinateL2Norm_eq_norm,coordinateL2Norm_eq_norm]
    exact (Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv (Fin 3) ℝ).symm h)).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hcs : (h ⬝ᵥ (A *ᵥ h))^2 ≤ vectorSquare h * vectorSquare (A *ᵥ h) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h (A *ᵥ h)
  have hs : (h ⬝ᵥ (A *ᵥ h))^2 ≤ (ε * vectorSquare h)^2 := by
    rw [vectorSquare_eq_norm,vectorSquare_eq_norm] at hcs
    rw [vectorSquare_eq_norm]
    calc
      _ ≤ physicalEuclideanNorm h ^ 2 * physicalEuclideanNorm (A *ᵥ h) ^ 2 := hcs
      _ ≤ physicalEuclideanNorm h ^ 2 * (ε * physicalEuclideanNorm h)^2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (physicalEuclideanNorm_nonneg _) (mul_nonneg hε (physicalEuclideanNorm_nonneg _))).2 hm)
          (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hε (vectorSquare_nonneg _))).1
    (by simpa only [sq_abs] using hs)

private theorem balance_energy (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d h : Vec)
    (ε : ℝ) (hA : ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ ε) :
    |(2 * vectorSquare (quadraticMatrix Q *ᵥ h) + 3 * matrixSquare (contraction C h) +
        vectorSquare (diagonal d *ᵥ h)) - vectorSquare h| ≤ ε * vectorSquare h := by
  have h := energy_error _ ε hA h
  rwa [sub_mulVec,dotProduct_sub,one_mulVec,moment_energy,dot_square_self] at h

private theorem vector_scale (x : Vec) (a : ℝ) :
    vectorSquare (a • x) = a^2 * vectorSquare x := by
  simp [vectorSquare,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem dot_scale_left (x y : Vec) (a : ℝ) :
    (a • x) ⬝ᵥ y = a * (x ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dot_scale_right (x y : Vec) (a : ℝ) :
    x ⬝ᵥ (a • y) = a * (x ⬝ᵥ y) := by
  rw [dotProduct_comm,dot_scale_left,dotProduct_comm y x]

private theorem cubic_eval (C : SymmetricTensor 3) (x y z : Vec) :
    C.val ![x,y,z] = y ⬝ᵥ (contraction C x *ᵥ z) := by
  rw [tensor_expand_coordinates]
  let e := (tensorWordHeadTailEquiv 2).trans
    (Equiv.prodCongr (Equiv.refl (Fin 3)) (finTwoArrowEquiv (Fin 3)))
  have hh := e.symm.sum_comp (fun a : Fin 3 → Fin 3 =>
    (∏ j, (![x,y,z] : Fin 3 → Vec) j (a j)) * C.val (fun j => Pi.single (a j) 1))
  rw [← hh]
  have hh' (i j k : Fin 3) : e.symm (i,(j,k)) = ![i,j,k] := by
    funext l
    fin_cases l <;> rfl
  simp only [Fintype.sum_prod_type,hh',Fin.prod_univ_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, x i * y j * z k * cubicEntry C i j k) = _
  simp only [dotProduct,Matrix.mulVec,contraction,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private theorem contraction_scale (C : SymmetricTensor 3) (x y : Vec) (a b : ℝ) :
    contraction C (a • x + b • y) = a • contraction C x + b • contraction C y := by
  ext i j
  simp [contraction,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

private theorem quadratic_rankOne_entries (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (a ν h : Vec) (H : ∀ i j, quadraticAction Q C (rankOne a ν) h i j = 0) :
    contraction C h =
      -(rankOne ν (quadraticMatrix Q *ᵥ a) + rankOne (quadraticMatrix Q *ᵥ a) ν) := by
  ext i j
  have hh := H i j
  simp only [quadraticAction, contraction, rankOne, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    Matrix.neg_apply] at hh ⊢
  have hc : (∑ x : Fin 3, a x * ν i * quadraticMatrix Q x j) =
        ∑ x : Fin 3, ν i * (quadraticMatrix Q j x * a x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [show quadraticMatrix Q x j = quadraticMatrix Q j x from quadratic_symmetric Q x j]
    ring
  have hd : (∑ x : Fin 3, quadraticMatrix Q i x * (a x * ν j)) =
        ∑ x : Fin 3, (quadraticMatrix Q i x * a x) * ν j := by
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hc,hd] at hh
  linarith only [hh]

private theorem rankOne_vector (a ν x : Vec) : rankOne a ν *ᵥ x = (ν ⬝ᵥ x) • a := by
  funext i
  simp [rankOne,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul,mul_comm,mul_assoc,mul_left_comm]

private theorem contraction_kill_from_left (C : SymmetricTensor 3) (a x : Vec)
    (hc : contraction C a = 0) : contraction C x *ᵥ a = 0 := by
  funext i
  have ex (j : Fin 3) : contraction C x i j * a j = ∑ k : Fin 3, x k * a j * cubicEntry C j k i := by
    simp only [contraction,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [cubic_swap_first C j k i,cubic_swap_last C k j i]
      ring
  have he : (contraction C x *ᵥ a) i = ∑ k : Fin 3, x k * contraction C a k i := by
    change (∑ j : Fin 3, contraction C x i j * a j) = _
    simp only [ex]
    rw [Finset.sum_comm]
    simp only [contraction,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  simp [he,hc]

private theorem rankOne_orthogonal (α β γ : ℝ) (a ν : Vec)
    (h : triangularPart α β γ = rankOne a ν) :
    a ⬝ᵥ ν = 0 := by
  have hh (i : Fin 3) : a i * ν i = 0 := by
    have hzero : triangularPart α β γ i i = 0 := by
      fin_cases i <;> rfl
    rw [h] at hzero
    exact hzero
  exact Finset.sum_eq_zero fun i _ => hh i

private theorem symmetric_dot (Q : SymmetricTensor 2) (a b : Vec) :
    a ⬝ᵥ (quadraticMatrix Q *ᵥ b) = b ⬝ᵥ (quadraticMatrix Q *ᵥ a) := by
  have hsym : (quadraticMatrix Q).transpose = quadraticMatrix Q := by
    ext i j; exact quadratic_symmetric Q j i
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hsym,dotProduct_comm]

private theorem dot_q_orthogonal (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (a ν h ell : Vec) (hν : ν ≠ 0) (horth : a ⬝ᵥ ν = 0)
    (hCa : contraction C a = 0)
    (hl : quadraticMatrix Q *ᵥ h + (rankOne a ν).transpose *ᵥ ell = 0)
    (hq : ∀ i j, quadraticAction Q C (rankOne a ν) h i j = 0) :
    a ⬝ᵥ (quadraticMatrix Q *ᵥ a) = 0 ∧ h ⬝ᵥ (quadraticMatrix Q *ᵥ a) = 0 := by
  let q := quadraticMatrix Q *ᵥ a
  have hT := quadratic_rankOne_entries Q C a ν h hq
  have hTa : contraction C h *ᵥ a = 0 := contraction_kill_from_left C a h hCa
  have hνa : ν ⬝ᵥ a = 0 := by rwa [dotProduct_comm]
  rw [hT,neg_mulVec,add_mulVec,rankOne_vector,rankOne_vector,hνa,zero_smul,add_zero,neg_eq_zero] at hTa
  have hq₁ : q ⬝ᵥ a = 0 := by
    rcases smul_eq_zero.mp hTa with hz | hz
    · exact hz
    · exact False.elim (hν hz)
  refine ⟨by rwa [dotProduct_comm],?_⟩
  have hlin : quadraticMatrix Q *ᵥ h = -((a ⬝ᵥ ell) • ν) := by
    have he : (rankOne a ν).transpose = rankOne ν a := by
      ext i j
      exact mul_comm _ _
    rw [he,rankOne_vector] at hl
    exact eq_neg_of_add_eq_zero_left hl
  rw [← symmetric_dot Q a h,hlin,dotProduct_neg,dot_scale_right,horth,mul_zero,neg_zero]

private def unit (x : Vec) : Vec := (Real.sqrt (vectorSquare x))⁻¹ • x

private theorem unit_square (x : Vec) (hx : x ≠ 0) : vectorSquare (unit x) = 1 := by
  have hpos := vectorSquare_pos hx
  rw [unit,vector_scale,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']

private theorem unit_preserve_zero (x : Vec) (T : Mat) (hTx : T *ᵥ x = 0) :
    T *ᵥ unit x = 0 := by
  rw [unit,mulVec_smul,hTx,smul_zero]

private theorem contraction_unit_zero (C : SymmetricTensor 3) (x : Vec)
    (hx : contraction C x = 0) : contraction C (unit x) = 0 := by
  have h := contraction_scale C x x (Real.sqrt (vectorSquare x))⁻¹ 0
  simpa [unit,hx] using h

private theorem vector_sub (a b c : Vec) (s : ℝ) :
    a ⬝ᵥ (b - s • c) = a ⬝ᵥ b - s * (a ⬝ᵥ c) := by
  rw [dotProduct_sub,dot_scale_right]

private theorem unit_variation (a b : Vec) (hab : a ⬝ᵥ b = 0) :
    unit a ⬝ᵥ unit b = 0 := by
  simp [unit,dot_scale_left,dot_scale_right,hab]

private theorem rankOne_square_scalar (a ν x : Vec) :
    x ⬝ᵥ (rankOne a ν *ᵥ x) = (ν ⬝ᵥ x) * (x ⬝ᵥ a) := by
  rw [rankOne_vector,dot_scale_right]

private theorem cubic_at_a_is_zero (C : SymmetricTensor 3) (a v w : Vec)
    (ha : contraction C a = 0) :
    C.val ![a,v,w] = 0 ∧ C.val ![v,a,w] = 0 ∧ C.val ![v,w,a] = 0 := by
  have h₁ : C.val ![a,v,w] = 0 := by simp [cubic_eval,ha]
  have h₂ : C.val ![v,a,w] = 0 := by
    rw [cubic_eval,dotProduct_mulVec]
    have hs : (contraction C v).transpose = contraction C v := by
      ext i j
      exact contraction_symmetric C v j i
    rw [← mulVec_transpose,hs,contraction_kill_from_left C a v ha]
    exact zero_dotProduct _
  have h₃ : C.val ![v,w,a] = 0 := by
    rw [cubic_eval,contraction_kill_from_left C a v ha]
    exact dotProduct_zero _
  exact ⟨h₁,h₂,h₃⟩

private def basisMatrix (a e w : Vec) : Mat := fun i j => ![a,e,w] j i

private theorem basis_column (a e w : Vec) (i : Fin 3) :
    (basisMatrix a e w).transpose i = ![a,e,w] i := rfl

private theorem basis_orthogonal (a e w : Vec)
    (ha : vectorSquare a = 1) (he : vectorSquare e = 1) (hw : vectorSquare w = 1)
    (hae : a ⬝ᵥ e = 0) (haw : a ⬝ᵥ w = 0) (hew : e ⬝ᵥ w = 0) :
    let U := basisMatrix a e w
    U.transpose * U = 1 ∧ U * U.transpose = 1 := by
  dsimp only
  have h : (basisMatrix a e w).transpose * basisMatrix a e w = 1 := by
    ext i j
    change ![a,e,w] i ⬝ᵥ ![a,e,w] j = (1:Mat) i j
    fin_cases i <;> fin_cases j <;>
      simp [dot_square_self,ha,he,hw,hae,haw,hew,Matrix.one_apply,
        show e ⬝ᵥ a = 0 by rwa [dotProduct_comm],
        show w ⬝ᵥ a = 0 by rwa [dotProduct_comm],
        show w ⬝ᵥ e = 0 by rwa [dotProduct_comm]]
  exact ⟨h,Matrix.mul_eq_one_comm.mp h⟩

private theorem matrixSquare_transpose (M : Mat) :
    matrixSquare M.transpose = matrixSquare M := by
  simp only [matrixSquare, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem matrixSquare_right_orthogonal (M U : Mat) (hU : U * U.transpose = 1) :
    matrixSquare (M * U) = matrixSquare M := by
  unfold matrixSquare
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Matrix.mul_apply,mul_comm] using sum_sq_orthogonal_rows U hU (M i)

private theorem matrixSquare_conj_orthogonal (M U : Mat) (hU : U * U.transpose = 1) :
    matrixSquare (U.transpose * M * U) = matrixSquare M := by
  rw [matrixSquare_right_orthogonal _ U hU,← matrixSquare_transpose (U.transpose * M),
    Matrix.transpose_mul, Matrix.transpose_transpose,
    matrixSquare_right_orthogonal _ U hU, matrixSquare_transpose]

private theorem tensor_basis_component_sum (C : SymmetricTensor 3) (a e w : Vec)
    (hU : basisMatrix a e w * (basisMatrix a e w).transpose = 1) :
    tensorHSNorm C.val ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (C.val ![(![a,e,w] k),(![a,e,w] i),(![a,e,w] j)])^2 := by
  let U := basisMatrix a e w
  let T := C.val.compContinuousLinearMap (fun _ => frameLinearMap U)
  have sym : T ∈ symmetricTensorSubmodule 3 := by
    intro v σ
    exact symmetricTensor_perm C (fun i => frameLinearMap U (v i)) σ
  let D : SymmetricTensor 3 := ⟨T,sym⟩
  have hs : tensorHSNorm D.val = tensorHSNorm C.val :=
    tensorHSNorm_orthogonal_frame C.val U hU
  rw [← hs,full_cubic_square]
  have hr (k : Fin 3) : frameLinearMap U (coordinateVector k) = ![a,e,w] k := by
    rw [frameLinearMap_apply]
    change U *ᵥ Pi.single k 1 = _
    rw [Matrix.mulVec_single_one]
    exact basis_column a e w k
  have hs (i j k : Fin 3) :
      cubicEntry D k i j = C.val ![(![a,e,w] k),(![a,e,w] i),(![a,e,w] j)] := by
    change C.val (fun l => frameLinearMap U (coordinateVector (![k,i,j] l))) = _
    congr 1
    funext l
    fin_cases l <;> simp [hr]
  simp only [hs]

private theorem contraction_basis_component_sum (C : SymmetricTensor 3) (a e w x : Vec)
    (hU : basisMatrix a e w * (basisMatrix a e w).transpose = 1) :
    matrixSquare (contraction C x) =
      ∑ i : Fin 3, ∑ j : Fin 3, (C.val ![x,(![a,e,w] i),(![a,e,w] j)])^2 := by
  rw [← matrixSquare_conj_orthogonal (contraction C x) (basisMatrix a e w) hU]
  unfold matrixSquare
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [cubic_eval]
  rw [← basis_column a e w i, ← basis_column a e w j]
  change (((basisMatrix a e w).transpose * contraction C x) *ᵥ
    (basisMatrix a e w).transpose j) i = _
  rw [← Matrix.mulVec_mulVec]
  rfl

private theorem cubic_eval_swap (C : SymmetricTensor 3) (x y z : Vec) :
    C.val ![x,y,z] = C.val ![y,x,z] := by
  have hs := symmetricTensor_perm C (![y,x,z] : Fin 3 → Vec) (Equiv.swap 0 1)
  have hm : (![y,x,z] : Fin 3 → Vec) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![x,y,z] := by
    funext i
    fin_cases i <;> rfl
  rwa [hm] at hs

private theorem cubic_eval_tail (C : SymmetricTensor 3) (x y z : Vec) :
    C.val ![x,y,z] = C.val ![x,z,y] := by
  rw [cubic_eval, cubic_eval C x z y, dotProduct_mulVec, ← mulVec_transpose]
  have hs : (contraction C x).transpose = contraction C x := by
    ext i j
    exact contraction_symmetric C x j i
  rw [hs,dotProduct_comm]

private theorem rotated_cubic_gap (C : SymmetricTensor 3) (a e w : Vec)
    (hU : basisMatrix a e w * (basisMatrix a e w).transpose = 1)
    (ha : contraction C a = 0) (he : C.val ![e,e,e] = 0) :
    tensorHSNorm C.val ^ 2 ≤ 3 * matrixSquare (contraction C w) := by
  rw [tensor_basis_component_sum C a e w hU,contraction_basis_component_sum C a e w w hU]
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    show vecHead (vecTail (![e,w] : Fin 2 → Vec)) = w from rfl,
    (cubic_at_a_is_zero C a _ _ ha).1,(cubic_at_a_is_zero C a _ _ ha).2.1,
    (cubic_at_a_is_zero C a _ _ ha).2.2,he,
    cubic_eval_swap C e w e,cubic_eval_swap C e w w,cubic_eval_tail C e e w,
    cubic_eval_tail C w e w, zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,add_zero]
  nlinarith only [sq_nonneg (C.val ![w,w,e]),sq_nonneg (C.val ![w,w,w])]

private theorem unnormalize (x : Vec) (hx : x ≠ 0) :
    Real.sqrt (vectorSquare x) • unit x = x := by
  rw [unit, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (vectorSquare_pos hx)).ne', one_smul]

private theorem quadratic_gap (Q : SymmetricTensor 2) (a w : Vec) (c : ℝ)
    (ha : vectorSquare a = 1) (hw : vectorSquare w = 1)
    (h : quadraticMatrix Q *ᵥ a = c • w) :
    vectorSquare (quadraticMatrix Q *ᵥ a) ≤ vectorSquare (quadraticMatrix Q *ᵥ w) := by
  have hcs : (a ⬝ᵥ (quadraticMatrix Q *ᵥ w))^2 ≤
      vectorSquare a * vectorSquare (quadraticMatrix Q *ᵥ w) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (quadraticMatrix Q *ᵥ w)
  rw [symmetric_dot Q a w,h,dot_scale_right,dot_square_self,hw,mul_one,ha,one_mul] at hcs
  simpa only [h,vector_scale,hw,mul_one] using hcs

private theorem rankOne_contradiction (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell h a ν : Vec) (ε : ℝ) (ha : a ≠ 0) (hν : ν ≠ 0) (haν : a ⬝ᵥ ν = 0)
    (hEa : diagonal d *ᵥ a = 0)
    (hl : quadraticMatrix Q *ᵥ h + (rankOne a ν).transpose *ᵥ ell = 0)
    (hq : ∀ i j, quadraticAction Q C (rankOne a ν) h i j = 0)
    (hc : ∀ i j k, cubicAction C (rankOne a ν) i j k = 0)
    (hA : ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ ε)
    (hε : ε < 1) (hC : 2*ε < tensorHSNorm C.val ^ 2) : False := by
  let q := quadraticMatrix Q *ᵥ a
  have hCa := contraction_vanish C a ν hν hc
  obtain ⟨haq,hhq⟩ := dot_q_orthogonal Q C a ν h ell hν haν hCa hl hq
  have hqn : q ≠ 0 := by
    intro hzero
    have hb := (abs_le.mp (balance_energy Q C d a ε hA)).1
    change -(ε * vectorSquare a) ≤
      2 * vectorSquare q + 3 * matrixSquare (contraction C a) +
        vectorSquare (diagonal d *ᵥ a) - vectorSquare a at hb
    simp [hzero,hCa,hEa,vectorSquare,matrixSquare] at hb
    have hpos := mul_pos (sub_pos.mpr hε) (vectorSquare_pos ha)
    change 0 < (1 - ε) * ∑ i, a i ^ 2 at hpos
    nlinarith only [hb,hpos]
  let t := (a ⬝ᵥ h) / vectorSquare a
  let k := h - t • a
  have hak : a ⬝ᵥ k = 0 := by
    change a ⬝ᵥ (h - t • a) = 0
    rw [vector_sub,dot_square_self]
    simp [t,div_mul_cancel₀ _ (vectorSquare_pos ha).ne']
  have hkq : k ⬝ᵥ q = 0 := by
    rw [dotProduct_comm,show k = h - t • a from rfl,vector_sub,dotProduct_comm q h,
      dotProduct_comm q a,hhq,haq,mul_zero,sub_self]
  have hCk : contraction C k = contraction C h := by
    have hs := contraction_scale C h a 1 (-t)
    simpa only [k,one_smul,neg_smul,sub_eq_add_neg,hCa,smul_zero,add_zero] using hs
  have hkn : k ≠ 0 := by
    intro hz
    have hh := rankOne_quadratic Q C a ν h hq
    have hCh : contraction C h = 0 := by
      rw [← hCk,hz]
      ext i j
      simp [contraction]
    rw [hCh] at hh
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (vectorSquare_pos hν)) (vectorSquare_pos hqn)
    change 2 * vectorSquare ν * vectorSquare q ≤ matrixSquare 0 at hh
    simp [matrixSquare] at hh
    exact (not_lt_of_ge hh) hp
  let A := unit a
  let e := unit k
  let w := unit q
  have hAs := unit_square a ha
  have hes := unit_square k hkn
  have hws := unit_square q hqn
  have heq : e ⬝ᵥ q = 0 := by
    simp [e,unit,dot_scale_left,hkq]
  have hAE := unit_preserve_zero a (diagonal d) hEa
  have hAC := contraction_unit_zero C a hCa
  have heee : C.val ![e,e,e] = 0 := by
    have hCe : contraction C e = (Real.sqrt (vectorSquare k))⁻¹ • contraction C h := by
      have hs := contraction_scale C k a (Real.sqrt (vectorSquare k))⁻¹ 0
      simpa only [e,unit,zero_smul,add_zero,hCk] using hs
    have hT := quadratic_rankOne_entries Q C a ν h hq
    change contraction C h = -(rankOne ν q + rankOne q ν) at hT
    have hqe : q ⬝ᵥ e = 0 := by rwa [dotProduct_comm]
    rw [cubic_eval,hCe,smul_mulVec_assoc,dot_scale_right,hT,neg_mulVec,add_mulVec,
      dotProduct_neg,dotProduct_add,rankOne_square_scalar,rankOne_square_scalar]
    simp [heq,hqe]
  have hU := (basis_orthogonal A e w hAs hes hws (unit_variation a k hak)
    (unit_variation a q haq) (unit_variation k q hkq)).2
  have hCG := rotated_cubic_gap C A e w hU hAC heee
  have hQ : quadraticMatrix Q *ᵥ A =
      ((Real.sqrt (vectorSquare a))⁻¹ * Real.sqrt (vectorSquare q)) • w := by
    change quadraticMatrix Q *ᵥ ((Real.sqrt (vectorSquare a))⁻¹ • a) = _
    rw [mulVec_smul,← smul_smul]
    exact congrArg ((Real.sqrt (vectorSquare a))⁻¹ • ·) (unnormalize q hqn).symm
  have hQG := quadratic_gap Q A w _ hAs hws hQ
  have hbA := (abs_le.mp (balance_energy Q C d A ε hA)).1
  have hbw := (abs_le.mp (balance_energy Q C d w ε hA)).2
  rw [hAs,hAC,hAE] at hbA
  simp [matrixSquare,vectorSquare] at hbA
  rw [hws,mul_one] at hbw
  have hbA' : 1 - ε ≤ 2 * vectorSquare (quadraticMatrix Q *ᵥ A) := by
    simp only [vectorSquare]
    linarith only [hbA]
  nlinarith only [hbA',hbw,hQG,hCG,hC,vectorSquare_nonneg (diagonal d *ᵥ w)]

private theorem diagonal_defect (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d : Vec) (ε : ℝ) (hA : ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ ε)
    (i : Fin 3) :
    |jetMoment Q C i i + d i ^ 2 - 1| ≤ ε := by
  have hb := energy_error _ ε hA (coordinateVector i)
  have hvec : vectorSquare (coordinateVector i) = 1 := by
    rw [← dot_square_self]
    exact single_one_dotProduct i (coordinateVector i) |>.trans (by simp [coordinateVector])
  rw [matrix_coordinateVector,hvec,mul_one] at hb
  change |Pi.single i 1 ⬝ᵥ (jetMoment Q C + diagonal d * diagonal d - 1).transpose i| ≤ ε at hb
  rw [single_one_dotProduct,Matrix.transpose_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.diagonal_mul] at hb
  simpa [pow_two] using hb

private theorem kernel_zero (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (h u : Vec)
    (hd₀ : d 0 = r*d 1) (hd₁ : d 1 = s*d 2) (ε : ℝ)
    (hA : ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ ε)
    (hε : ε < 1) (hC : 2*ε < tensorHSNorm C.val ^ 2)
    (hzero : kernelConditions Q C d ell r s h u) :
    h = 0 ∧ u = 0 := by
  obtain ⟨hl,hq,hc,ht,ho⟩ := hzero
  obtain ⟨h12,_,h23,hn,hEn⟩ := shape_kernel d u r s hd₀ hd₁ ho
  rw [hn] at hl hq hc hEn
  by_cases hz : triangularPart (u 0) (u 1) (u 2) = 0
  · have u₀ : u 0 = 0 := congrFun (congrFun hz 0) 1
    have u₁ : u 1 = 0 := congrFun (congrFun hz 0) 2
    have u₂ : u 2 = 0 := congrFun (congrFun hz 1) 2
    refine ⟨?_, ?_⟩
    · have hh : quadraticMatrix Q *ᵥ h = 0 := by simpa [hz] using hl
      have hcontr : contraction C h = 0 := by
        ext i j
        simpa [quadraticAction,hz,contraction] using hq i j
      by_contra hne
      have hb := (abs_le.mp (balance_energy Q C d h ε hA)).1
      change -(ε * vectorSquare h) ≤
        2 * vectorSquare (quadraticMatrix Q *ᵥ h) + 3 * matrixSquare (contraction C h) +
          vectorSquare (diagonal d *ᵥ h) - vectorSquare h at hb
      simp [hh,hcontr,ht,vectorSquare,matrixSquare] at hb
      have hpos := mul_pos (sub_pos.mpr hε) (vectorSquare_pos hne)
      change 0 < (1 - ε) * ∑ i, h i ^ 2 at hpos
      nlinarith only [hb,hpos]
    · funext j
      fin_cases j
      · exact u₀
      · exact u₁
      · exact u₂
  · by_cases hα : u 0 = 0
    · obtain ⟨a,ν,ha,hν,hN⟩ := rankOne_factors _ _ _ (Or.inl hα) hz
      rw [hN] at hl hq hc hEn
      exact (rankOne_contradiction Q C d ell h a ν ε ha hν
        (rankOne_orthogonal _ _ _ _ _ hN) (rankOne_stopped_left d a ν hν hEn)
        hl hq hc hA hε hC).elim
    · by_cases hγ : u 2 = 0
      · obtain ⟨a,ν,ha,hν,hN⟩ := rankOne_factors _ _ _ (Or.inr hγ) hz
        rw [hN] at hl hq hc hEn
        exact (rankOne_contradiction Q C d ell h a ν ε ha hν
          (rankOne_orthogonal _ _ _ _ _ hN) (rankOne_stopped_left d a ν hν hEn)
          hl hq hc hA hε hC).elim
      · have hr : r = 0 := (mul_eq_zero.mp h12).resolve_right hα
        have hd0 : d 0 = 0 := by simp [hd₀,hr]
        have him := (rank_two_triangular_coordinate_part Q C h _ _ _ hα hγ hc hq).2.2
        have hb0 := (abs_le.mp (diagonal_defect Q C d ε hA 0)).1
        have hb2 := (abs_le.mp (diagonal_defect Q C d ε hA 2)).2
        simp only [hd0,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hb0
        exfalso
        nlinarith only [him,hb0,hb2,hC,sq_nonneg (d 2)]

/-- Paper II II367–369, with the operator norm and the literal
    augmented derivative on the compactified shapes. -/
theorem non_small_cubic_tensor (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s ε : ℝ)
    (_hd0 : 0 ≤ d 0) (_hd1 : d 0 ≤ d 1) (_hd2 : d 1 ≤ d 2) (_hd3 : d 2 ≤ 1)
    (_hr0 : 0 ≤ r) (_hr1 : r ≤ 1) (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (hd₀ : d 0 = r*d 1) (hd₁ : d 1 = s*d 2)
    (hA : ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ ε)
    (hε : ε < 1) (hC : 2*ε < tensorHSNorm C.val ^ 2) :
    Function.Injective (literalAugmented Q C d ell r s) := by
  intro a b hf
  have hf' : augmentedDifferential Q C d ell r s a = augmentedDifferential Q C d ell r s b := by
    rw [coordinate_readout,coordinate_readout,hf]
  have h := kernel_zero Q C d ell r s (a.1-b.1) (a.2-b.2) hd₀ hd₁ ε hA hε hC
    (output_sub Q C d ell r s a b hf')
  exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)

end PaperII.CubicComplement
