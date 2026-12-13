import PaperILean.PaperIIRankTwo
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

open scoped Matrix BigOperators
open Matrix PaperI PaperII.RankTwo

noncomputable section
namespace PaperII.SmallCubic

abbrev Vec := PhysicalSpace
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Squared Euclidean norm in the original three frame coordinates. -/
def vectorSquare (x : Vec) : ℝ := ∑ i, (x i)^2

/-- Squared Hilbert–Schmidt norm with both ordered matrix indices. -/
def matrixSquare (A : Mat) : ℝ := ∑ i, ∑ j, (A i j)^2

def normalLinear (r s : ℝ) (u : Vec) : Mat :=
  !![0,u 0,u 1; -r^2*u 0,0,u 2; -(r*s)^2*u 1,-s^2*u 2,0]

def physicalSkew (r s : ℝ) (u : Vec) : Mat :=
  !![0,r*u 0,r*s*u 1; -r*u 0,0,s*u 2; -(r*s)*u 1,-s*u 2,0]

def contraction (C : SymmetricTensor 3) (h : Vec) : Mat :=
  fun i j => ∑ k, h k * cubicEntry C k i j

def rankOne (a ν : Vec) : Mat := fun i j => a i * ν j

def momentStop (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d : Vec) : Prop :=
  ∀ h : Vec, vectorSquare h ≤ h ⬝ᵥ
    ((jetMoment Q C + diagonal d * diagonal d) *ᵥ h)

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

private theorem contraction_bound_sq (C : SymmetricTensor 3) (h : Vec) :
    matrixSquare (contraction C h) ≤ (tensorHSNorm C.val)^2 * vectorSquare h := by
  rw [full_cubic_square, vectorSquare, matrixSquare, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h (fun k : Fin 3 => cubicEntry C k i j)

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

private theorem rankOne_linear (Q : SymmetricTensor 2) (ell a ν h : Vec)
    (hl : quadraticMatrix Q *ᵥ h + (rankOne a ν).transpose *ᵥ ell = 0) :
    vectorSquare (quadraticMatrix Q *ᵥ h) ≤ vectorSquare ν * (vectorSquare a * vectorSquare ell) := by
  have hv (i : Fin 3) : (quadraticMatrix Q *ᵥ h) i = -ν i * (a ⬝ᵥ ell) := by
    have hh := congrFun hl i
    change (quadraticMatrix Q *ᵥ h) i + ∑ j, (a j * ν i) * ell j = 0 at hh
    have he : (∑ j : Fin 3, (a j * ν i) * ell j) = ν i * (a ⬝ᵥ ell) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he] at hh
    linarith only [hh]
  simp only [vectorSquare, hv, mul_pow, neg_sq, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a ell)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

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

private theorem rankOne_stopping_contradiction (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell h a ν : Vec) (ha : a ≠ 0) (hn : ν ≠ 0)
    (hC : tensorHSNorm C.val ≤ 1/4)
    (hproduct : tensorHSNorm C.val * physicalEuclideanNorm ell ≤ 1/4)
    (hstop : momentStop Q C d)
    (hea : diagonal d *ᵥ a = 0) (heh : diagonal d *ᵥ h = 0)
    (hl : quadraticMatrix Q *ᵥ h + (rankOne a ν).transpose *ᵥ ell = 0)
    (hq : ∀ i j, quadraticAction Q C (rankOne a ν) h i j = 0)
    (hc : ∀ i j k, cubicAction C (rankOne a ν) i j k = 0) : False := by
  let t := tensorHSNorm C.val
  have ht : t ≥ 0 := tensorHSNorm_nonneg _
  have ht₂ : t^2 ≤ 1/16 := by
    exact (sq_le_sq₀ ht (by norm_num : (0:ℝ) ≤ 1/4)).2 hC |>.trans_eq (by norm_num)
  have hv₀ : vectorSquare 0 = 0 := by simp [vectorSquare]
  have hm₀ : matrixSquare 0 = 0 := by simp [matrixSquare]
  have hsa := hstop a
  rw [moment_energy, hea, contraction_vanish C a ν hn hc, hv₀, hm₀, mul_zero, add_zero, add_zero] at hsa
  have hsh := hstop h
  rw [moment_energy, heh, hv₀, add_zero] at hsh
  have hc_upper := contraction_bound_sq C h
  change matrixSquare (contraction C h) ≤ t^2 * vectorSquare h at hc_upper
  have bass : t^2 * vectorSquare h ≤ (1/16) * vectorSquare h :=
    mul_le_mul_of_nonneg_right ht₂ (vectorSquare_nonneg _)
  have hh : vectorSquare h ≤ 4 * vectorSquare (quadraticMatrix Q *ᵥ h) := by
    linarith only [hsh, hc_upper, bass, vectorSquare_nonneg (quadraticMatrix Q *ᵥ h)]
  have hlinear := rankOne_linear Q ell a ν h hl
  have hqa := rankOne_quadratic Q C a ν h hq
  have haν : 0 < vectorSquare ν * vectorSquare a :=
    mul_pos (vectorSquare_pos hn) (vectorSquare_pos ha)
  have hprod2 : t^2 * vectorSquare ell ≤ 1/16 := by
    rw [vectorSquare_eq_norm, ← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg ht (physicalEuclideanNorm_nonneg _))
      (by norm_num : (0:ℝ) ≤ 1/4)).2 hproduct |>.trans_eq (by norm_num)
  have hle : vectorSquare ν * vectorSquare a ≤ (1/4) * (vectorSquare ν * vectorSquare a) := by
    calc
      vectorSquare ν * vectorSquare a ≤ 2 * vectorSquare ν *
          vectorSquare (quadraticMatrix Q *ᵥ a) := by
        simpa only [mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left hsa (vectorSquare_nonneg ν)
      _ ≤ matrixSquare (contraction C h) := hqa
      _ ≤ t^2 * vectorSquare h := hc_upper
      _ ≤ t^2 * (4 * vectorSquare (quadraticMatrix Q *ᵥ h)) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ ≤ t^2 * (4 * (vectorSquare ν * (vectorSquare a * vectorSquare ell))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlinear (by norm_num)) (sq_nonneg _)
      _ = 4 * (vectorSquare ν * vectorSquare a) * (t^2 * vectorSquare ell) := by ring
      _ ≤ 4 * (vectorSquare ν * vectorSquare a) * (1/16) :=
        mul_le_mul_of_nonneg_left hprod2 (mul_nonneg (by norm_num) haν.le)
      _ = (1/4) * (vectorSquare ν * vectorSquare a) := by ring
  linarith only [hle, haν]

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

/-- The linear kernel conditions for the original degree-three affine derivative
    and physical translation–rotation augmentation. -/
def kernelConditions (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (h u : Vec) : Prop :=
  let N := normalLinear r s u
  quadraticMatrix Q *ᵥ h + N.transpose *ᵥ ell = 0 ∧
    (∀ i j, quadraticAction Q C N h i j = 0) ∧
    (∀ i j k, cubicAction C N i j k = 0) ∧
    diagonal d *ᵥ h = 0 ∧ physicalSkew r s u = 0

private theorem kernel_zero (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (h u : Vec)
    (hd₀ : d 0 = r*d 1) (hd₁ : d 1 = s*d 2) (g : ℝ) (hg : 0 < g)
    (hC : tensorHSNorm C.val ≤ (1:ℝ)/4)
    (hproduct : tensorHSNorm C.val * physicalEuclideanNorm ell ≤ (1:ℝ)/4)
    (hstop : momentStop Q C d)
    (hgap : ∀ i j : Fin 3, i < j → jetMoment Q C i i - jetMoment Q C j j ≥
      g * (1 - (if i = 0 then if j = 1 then r else r*s else s)^2))
    (hzero : kernelConditions Q C d ell r s h u) :
    h = 0 ∧ u = 0 := by
  obtain ⟨hl,hq,hc,ht,ho⟩ := hzero
  obtain ⟨h12,h13,h23,hn,hEn⟩ := shape_kernel d u r s hd₀ hd₁ ho
  rw [hn] at hl hq hc hEn
  by_cases hz : triangularPart (u 0) (u 1) (u 2) = 0
  · have u₀ : u 0 = 0 := congrFun (congrFun hz 0) 1
    have u₁ : u 1 = 0 := congrFun (congrFun hz 0) 2
    have u₂ : u 2 = 0 := congrFun (congrFun hz 1) 2
    refine ⟨?_, ?_⟩
    · have hh : quadraticMatrix Q *ᵥ h = 0 := by simpa [hz] using hl
      have hcontr : contraction C h = 0 := by
        ext i j
        simpa [quadraticAction, hz, contraction] using hq i j
      have hhstop := hstop h
      rw [moment_energy, hh, hcontr, ht] at hhstop
      have hn : vectorSquare h ≤ 0 := by simpa [vectorSquare, matrixSquare] using hhstop
      by_contra he
      exact (not_lt_of_ge hn) (vectorSquare_pos he)
    · funext j
      fin_cases j
      · exact u₀
      · exact u₁
      · exact u₂
  · by_cases hα : u 0 = 0
    · obtain ⟨a,ν,ha,hν,hN⟩ := rankOne_factors _ _ _ (Or.inl hα) hz
      rw [hN] at hl hq hc hEn
      exact (rankOne_stopping_contradiction Q C d ell h a ν ha hν hC hproduct hstop
        (rankOne_stopped_left d a ν hν hEn) ht hl hq hc).elim
    · by_cases hγ : u 2 = 0
      · obtain ⟨a,ν,ha,hν,hN⟩ := rankOne_factors _ _ _ (Or.inr hγ) hz
        rw [hN] at hl hq hc hEn
        exact (rankOne_stopping_contradiction Q C d ell h a ν ha hν hC hproduct hstop
          (rankOne_stopped_left d a ν hν hEn) ht hl hq hc).elim
      · have hr : r = 0 := (mul_eq_zero.mp h12).resolve_right hα
        have hs : s = 0 := (mul_eq_zero.mp h23).resolve_right hγ
        have him := (rank_two_triangular_coordinate_part Q C h _ _ _ hα hγ hc hq).2.2
        have hgap' := hgap 0 2 (by decide)
        norm_num [hr, hs, show (2:Fin 3) ≠ 1 by decide] at hgap'
        exfalso
        nlinarith only [him,hgap',hg,sq_nonneg (tensorHSNorm C.val)]

/-- The actual output coordinates of the augmented differential. The second
    and third factors list every ordered component of the symmetric derivatives. -/
def augmentedDifferential (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (input : Vec × Vec) :
    Vec × Mat × (Fin 3 → Fin 3 → Fin 3 → ℝ) × Vec × Mat :=
  let (h,u) := input
  let N := normalLinear r s u
  (quadraticMatrix Q *ᵥ h + N.transpose *ᵥ ell,
    quadraticAction Q C N h, cubicAction C N,
    diagonal d *ᵥ h, physicalSkew r s u)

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

/-- Paper II II390–400 on its full compactified shape set. The gap and
    stopping conditions are the original diagonal moment and form inequalities. -/
theorem small_cubic_tensor_and_linear_product :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell : Vec) (r s g : ℝ),
        0 ≤ d 0 → d 0 ≤ d 1 → d 1 ≤ d 2 → d 2 ≤ 1 →
        0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 → d 0 = r*d 1 → d 1 = s*d 2 →
        0 < g → tensorHSNorm C.val ≤ c₀ →
        tensorHSNorm C.val * physicalEuclideanNorm ell ≤ c₀ →
        momentStop Q C d →
        (∀ i j : Fin 3, i ≠ j → jetMoment Q C i j = 0) →
        (∀ i j : Fin 3, i < j → jetMoment Q C i i - jetMoment Q C j j ≥
          g * (1 - (if i = 0 then if j = 1 then r else r*s else s)^2)) →
        Function.Injective (augmentedDifferential Q C d ell r s) := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro Q C d ell r s g _ _ _ _ _ _ _ _ hd₀ hd₁ hg hC hprod hstop _ hgap a b hf
  have hh := kernel_zero Q C d ell r s (a.1-b.1) (a.2-b.2) hd₀ hd₁ g hg hC hprod
    hstop hgap (output_sub Q C d ell r s a b hf)
  exact Prod.ext (sub_eq_zero.mp hh.1) (sub_eq_zero.mp hh.2)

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


/-- The literal trilinear insertion and quadratic contraction before taking any
    tensor coordinates. -/
def literalAugmented (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (input : Vec × Vec) :
    Vec × Mat × ((Fin 3 → Vec) → ℝ) × Vec × Mat :=
  let (h,u) := input
  let N := normalLinear r s u
  (quadraticMatrix Q *ᵥ h + N.transpose *ᵥ ell,
    (fun i j => C.val ![h,coordinateVector i,coordinateVector j] +
      (N.transpose * quadraticMatrix Q + quadraticMatrix Q * N) i j),
    (fun v => ∑ l : Fin 3, C.val (Function.update v l (N *ᵥ v l))),
    diagonal d *ᵥ h, physicalSkew r s u)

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

/-- Paper II II390–400 for the actual augmented differential, including all
    trilinear inputs to the cubic slot-insertion component. -/
theorem small_cubic_tensor_and_small_linear_product :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell : Vec) (r s g : ℝ),
        0 ≤ d 0 → d 0 ≤ d 1 → d 1 ≤ d 2 → d 2 ≤ 1 →
        0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 → d 0 = r*d 1 → d 1 = s*d 2 →
        0 < g → tensorHSNorm C.val ≤ c₀ →
        tensorHSNorm C.val * physicalEuclideanNorm ell ≤ c₀ →
        momentStop Q C d →
        (∀ i j : Fin 3, i ≠ j → jetMoment Q C i j = 0) →
        (∀ i j : Fin 3, i < j → jetMoment Q C i i - jetMoment Q C j j ≥
          g * (1 - (if i = 0 then if j = 1 then r else r*s else s)^2)) →
        Function.Injective (literalAugmented Q C d ell r s) := by
  obtain ⟨c,hc,hwhole⟩ := small_cubic_tensor_and_linear_product
  refine ⟨c,hc,?_⟩
  intro Q C d ell r s g hd0 hd1 hd2 hd3 hr0 hr1 hs0 hs1 he0 he1 hg hC hprod hstop hdiag hgap a b hf
  apply hwhole Q C d ell r s g hd0 hd1 hd2 hd3 hr0 hr1 hs0 hs1 he0 he1 hg hC hprod hstop hdiag hgap
  rw [coordinate_readout,coordinate_readout,hf]

end PaperII.SmallCubic
