import PaperILean.PaperIICubicComplement
import PaperILean.PublishedRealAlgebraicAssumptions
import Mathlib.Tactic

/-! Paper II II419–431. The parameter of the cited compact inequality is
explicit. The compact witnesses include the unit input direction. -/
noncomputable section
open scoped Matrix.L2OpNorm Matrix BigOperators
open Matrix PaperI FirstOrder
namespace PaperII.CubicThresholds

open PaperII.RankTwo PaperII.SmallCubic
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Polynomial instance of the compact semialgebraic inequality cited at II417.
The two evaluated polynomials are continuous and semialgebraic functions. -/
def PublishedCompactLojasiewicz : Prop :=
  ∀ {ι : Type} [Finite ι] (S : Set (ι → ℝ)),
    IsCompact S → HasPolynomialSignDescription S →
    ∀ f g : MvPolynomial ι ℝ,
      (∀ x ∈ S, MvPolynomial.eval x f = 0 → MvPolynomial.eval x g = 0) →
      ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 0 < C ∧
        ∀ x ∈ S, |MvPolynomial.eval x g| ^ A ≤ C * |MvPolynomial.eval x f|

abbrev Coordinate :=
  (Fin 2 → Fin 3) ⊕ (Fin 3 → Fin 3) ⊕ (Fin 3) ⊕ (Fin 3) ⊕ (Fin 3) ⊕ (Fin 3) ⊕ (Fin 4)

namespace Coordinate
@[match_pattern] abbrev quadratic (w : Fin 2 → Fin 3) : Coordinate := .inl w
@[match_pattern] abbrev cubic (w : Fin 3 → Fin 3) : Coordinate := .inr (.inl w)
@[match_pattern] abbrev length (i : Fin 3) : Coordinate := .inr (.inr (.inl i))
@[match_pattern] abbrev scaledLinear (i : Fin 3) : Coordinate := .inr (.inr (.inr (.inl i)))
@[match_pattern] abbrev translation (i : Fin 3) : Coordinate := .inr (.inr (.inr (.inr (.inl i))))
@[match_pattern] abbrev rotation (i : Fin 3) : Coordinate := .inr (.inr (.inr (.inr (.inr (.inl i)))))
@[match_pattern] abbrev ratio12 : Coordinate := .inr (.inr (.inr (.inr (.inr (.inr 0)))))
@[match_pattern] abbrev ratio23 : Coordinate := .inr (.inr (.inr (.inr (.inr (.inr 1)))))
@[match_pattern] abbrev invHeight : Coordinate := .inr (.inr (.inr (.inr (.inr (.inr 2)))))
@[match_pattern] abbrev threshold : Coordinate := .inr (.inr (.inr (.inr (.inr (.inr 3)))))
end Coordinate

abbrev Output :=
  (Fin 3) ⊕ ((Fin 3) × (Fin 3)) ⊕ ((Fin 3) × (Fin 3) × (Fin 3)) ⊕ (Fin 3) ⊕ ((Fin 3) × (Fin 3))

namespace Output
@[match_pattern] abbrev linear (i : Fin 3) : Output := .inl i
@[match_pattern] abbrev quadratic (i j : Fin 3) : Output := .inr (.inl (i,j))
@[match_pattern] abbrev cubic (i j k : Fin 3) : Output := .inr (.inr (.inl (i,j,k)))
@[match_pattern] abbrev translation (i : Fin 3) : Output := .inr (.inr (.inr (.inl i)))
@[match_pattern] abbrev rotation (i j : Fin 3) : Output := .inr (.inr (.inr (.inr (i,j))))
end Output

private abbrev P := MvPolynomial Coordinate ℝ
private abbrev State := Coordinate → ℝ
private abbrev Dir := Bool × Fin 3
private abbrev X : Coordinate → P := MvPolynomial.X

private def q {R : Type*} (x : Coordinate → R) (i j : Fin 3) : R :=
  x (.quadratic ![i,j])

private def c {R : Type*} (x : Coordinate → R) (i j k : Fin 3) : R :=
  x (.cubic ![i,j,k])

private def n {R : Type*} [CommRing R] (x : Coordinate → R) : Matrix (Fin 3) (Fin 3) R :=
  let r := x .ratio12
  let s := x .ratio23
  let u := fun i => x (.rotation i)
  !![0,u 0,u 1; -r^2*u 0,0,u 2; -(r*s)^2*u 1,-s^2*u 2,0]

private def omega {R : Type*} [CommRing R] (x : Coordinate → R) : Matrix (Fin 3) (Fin 3) R :=
  let r := x .ratio12
  let s := x .ratio23
  let u := fun i => x (.rotation i)
  !![0,r*u 0,r*s*u 1; -r*u 0,0,s*u 2; -(r*s)*u 1,-s*u 2,0]

private def m {R : Type*} [CommRing R] (x : Coordinate → R) (i j : Fin 3) : R :=
  2 * (∑ k : Fin 3, q x i k * q x k j) +
  3 * (∑ k : Fin 3, ∑ l : Fin 3, c x i k l * c x j k l)

private def s2 {R ι : Type*} [CommRing R] [Fintype ι] (f : ι → R) : R :=
  ∑ i, (f i)^2

private def ray {R : Type*} [CommRing R] (x : Coordinate → R) : Output → R
  | .linear i =>
      x .invHeight * (∑ j, q x i j * x (.translation j)) +
        ∑ j, n x j i * x (.scaledLinear j)
  | .quadratic i j => x .invHeight *
      ((∑ l, x (.translation l) * c x l i j) +
        ((∑ l, n x l i * q x l j) + ∑ l, q x i l * n x l j))
  | .cubic i j k => x .invHeight *
      (((∑ l : Fin 3, n x l i * c x l j k) +
        (∑ l : Fin 3, n x l j * c x i l k)) + ∑ l : Fin 3, n x l k * c x i j l)
  | .translation i => x .invHeight * (x (.length i) * x (.translation i))
  | .rotation i j => x .invHeight * omega x i j

private theorem n_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) (i j : Fin 3) :
    a (n x i j) = n (a ∘ x) i j := by
  fin_cases i <;> fin_cases j <;> simp [n, Function.comp_def]

private theorem omega_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) (i j : Fin 3) :
    a (omega x i j) = omega (a ∘ x) i j := by
  fin_cases i <;> fin_cases j <;> simp [omega, Function.comp_def]

private theorem m_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) (i j : Fin 3) :
    a (m x i j) = m (a ∘ x) i j := by
  simp [m, q, c, Function.comp_def, show (2 : R) = 1 + 1 by ring,
    show (3 : R) = 1 + 1 + 1 by ring, show (2 : S) = 1 + 1 by ring,
    show (3 : S) = 1 + 1 + 1 by ring]

private theorem ray_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) (p : Output) :
    a (ray x p) = ray (a ∘ x) p := by
  rcases p with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i | ⟨i,j⟩ <;>
    simp [ray, q, c, n_map, omega_map, Function.comp_def, Output.linear, Output.quadratic,
      Output.cubic, Output.translation, Output.rotation]

private theorem s2_map {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] (a : R →+* S)
    (x : ι → R) : a (s2 x) = s2 (a ∘ x) := by
  simp [s2, Function.comp_def]

private theorem variables_eval (x : State) : (⇑(MvPolynomial.eval x)) ∘ X = x := by
  funext i
  exact MvPolynomial.eval_X i

private lemma s2_eval (x : State) (f : ι → Coordinate) [Fintype ι] :
    MvPolynomial.eval x (s2 (X ∘ f)) = s2 (x ∘ f) := by
  rw [s2_map, ← Function.comp_assoc, variables_eval]

private def rayEnergy : P := s2 (ray X)

private lemma eval_rayEnergy (x : State) : MvPolynomial.eval x rayEnergy = s2 (ray x) := by
  rw [rayEnergy, s2_map]
  congr 1
  funext a
  exact (ray_map (MvPolynomial.eval x) X a).trans (by rw [variables_eval])

private def problemSize : P := X .invHeight * X .threshold

private lemma eval_problemSize (x : State) :
    MvPolynomial.eval x problemSize = x .invHeight * x .threshold := by simp [problemSize]

private def tensorFrom {k : ℕ} (a : (Fin k → Fin 3) → ℝ) : TensorSpace k :=
  ∑ w : Fin k → Fin 3, a w •
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
      (fun i => ContinuousLinearMap.proj (w i)))

private lemma tensorFrom_apply {k : ℕ} (a : (Fin k → Fin 3) → ℝ) (v : Fin k → Vec) :
    tensorFrom a v = ∑ w : Fin k → Fin 3, (∏ j, v j (w j)) * a w := by
  simp only [tensorFrom, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private lemma tensorFrom_coords {k : ℕ} (a : (Fin k → Fin 3) → ℝ) (v : Fin k → Fin 3) :
    tensorCoordinates (tensorFrom a) v = a v := by
  classical
  rw [tensorCoordinates, tensorFrom_apply]
  simp only [Pi.single_apply]
  have h (w : Fin k → Fin 3) :
      (∏ j : Fin k, if w j = v j then (1 : ℝ) else 0) = if w = v then 1 else 0 := by
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, forall_const, funext_iff]
  simp_rw [h]
  simp

private def PermInvariant {k : ℕ} (a : (Fin k → Fin 3) → ℝ) : Prop :=
  ∀ w (σ : Equiv.Perm (Fin k)), a (w ∘ σ) = a w

private lemma coords_invariant {k : ℕ} (T : SymmetricTensor k) :
    PermInvariant (tensorCoordinates T.val) := by
  intro w σ
  exact symmetricTensor_perm T (fun i => coordinateVector (w i)) σ

private def tensorOf {k : ℕ} (a : (Fin k → Fin 3) → ℝ) (h : PermInvariant a) :
    SymmetricTensor k := by
  refine ⟨tensorFrom a, ?_⟩
  intro v σ
  rw [tensorFrom_apply, tensorFrom_apply]
  let e := Equiv.arrowCongr σ (Equiv.refl (Fin 3))
  apply Fintype.sum_equiv e
  intro w
  rw [show a (e w) = a w from h w σ.symm]
  congr 1
  apply Fintype.prod_equiv σ
  intro j
  simp [e]

private lemma tensorOf_coords {k : ℕ} (a : (Fin k → Fin 3) → ℝ) (ha : PermInvariant a)
    (v : Fin k → Fin 3) : tensorCoordinates (tensorOf a ha).val v = a v :=
  tensorFrom_coords a v

private lemma tensorEntry_square_bound {k : ℕ} (T : TensorSpace k) (i : Fin k → Fin 3) :
    |tensorCoordinates T i| ≤ tensorHSNorm T := by
  rw [tensorHSNorm]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (tensorCoordinates T j)) (Finset.mem_univ i)

private lemma vecEntry_bound {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ coordinateL2Norm v := by
  rw [coordinateL2Norm]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private lemma coord_norm_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    coordinateL2Norm v = 0 → v = 0 := by
  intro h
  funext i
  have hi := vecEntry_bound v i
  rw [h] at hi
  exact abs_nonpos_iff.mp hi

/-- The ordered Euclidean readout of the full augmented derivative,
including all 27 cubic tensor components and both physical blocks. -/
def outputCoordinates (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell : Vec)
    (r s : ℝ) (h u : Vec) : Output → ℝ :=
  let J := augmentedDifferential Q C d ell r s (h,u)
  fun p => match p with
  | .linear i => J.1 i
  | .quadratic i j => J.2.1 i j
  | .cubic i j k => J.2.2.1 i j k
  | .translation i => J.2.2.2.1 i
  | .rotation i j => J.2.2.2.2 i j

private def inputCoordinates (h u : Vec) : Dir → ℝ
  | (false,i) => h i
  | (true,i) => u i

private def pack (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d e h u : Vec) (r s t b : ℝ) : State
  | .quadratic w => tensorCoordinates Q.val w
  | .cubic w => tensorCoordinates C.val w
  | .length i => d i
  | .scaledLinear i => e i
  | .translation i => h i
  | .rotation i => u i
  | .ratio12 => r
  | .ratio23 => s
  | .invHeight => t
  | .threshold => b

private lemma pack_tensors (x : State) (hq : PermInvariant (x ∘ Coordinate.quadratic))
    (hc : PermInvariant (x ∘ Coordinate.cubic)) :
    pack (tensorOf _ hq) (tensorOf _ hc) (x ∘ Coordinate.length) (x ∘ Coordinate.scaledLinear)
      (x ∘ Coordinate.translation) (x ∘ Coordinate.rotation)
      (x .ratio12) (x .ratio23) (x .invHeight) (x .threshold) = x := by
  funext i
  rcases i with i | i | i | i | i | i | i
  · exact tensorOf_coords _ _ _
  · exact tensorOf_coords _ _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

private lemma moment_pack (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d e h u : Vec) (r s t b : ℝ) (i j : Fin 3) :
    m (pack Q C d e h u r s t b) i j = jetMoment Q C i j := by
  simp [m, q, c, pack, jetMoment, cubicGram, quadraticMatrix, quadraticEntry, cubicEntry,
    Matrix.mul_apply, smul_eq_mul]

private lemma scale_ray (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell h u : Vec)
    (r s t b : ℝ) :
    ray (pack Q C d (t • ell) h u r s t b) = t • outputCoordinates Q C d ell r s h u := by
  have hn : n (pack Q C d (t • ell) h u r s t b) = normalLinear r s u := rfl
  have ho : omega (pack Q C d (t • ell) h u r s t b) = physicalSkew r s u := rfl
  funext p
  rcases p with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i | ⟨i,j⟩
  · simp only [ray, Output.linear, hn, outputCoordinates, augmentedDifferential, pack, q,
      quadraticMatrix, quadraticEntry, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · simp only [ray, Output.quadratic, hn, outputCoordinates, augmentedDifferential, pack, q, c,
      quadraticAction, quadraticMatrix, quadraticEntry, cubicEntry, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [ray, Output.cubic, hn, outputCoordinates, augmentedDifferential, pack, c,
      cubicAction, cubicEntry, Pi.smul_apply, smul_eq_mul]
  · simp only [ray, Output.translation, outputCoordinates, augmentedDifferential, pack,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  · simp only [ray, Output.rotation, ho, outputCoordinates, augmentedDifferential,
      pack, Pi.smul_apply, smul_eq_mul]

private lemma output_zero (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell h u : Vec)
    (r s : ℝ) (hz : outputCoordinates Q C d ell r s h u = 0) :
    augmentedDifferential Q C d ell r s (h,u) =
      augmentedDifferential Q C d ell r s (0,0) := by
  have hn : normalLinear r s (0 : Vec) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalLinear]
  have ho : physicalSkew r s (0 : Vec) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [physicalSkew]
  have hd : augmentedDifferential Q C d ell r s (0,0) = 0 := by
    unfold augmentedDifferential
    change (quadraticMatrix Q *ᵥ (0 : Vec) + (normalLinear r s 0).transpose *ᵥ ell,
      quadraticAction Q C (normalLinear r s 0) 0, cubicAction C (normalLinear r s 0),
      diagonal d *ᵥ (0 : Vec), physicalSkew r s 0) = 0
    rw [hn, ho]
    simp only [Matrix.transpose_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero,
      quadraticAction, cubicAction, Pi.zero_apply, Matrix.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.add_apply, Prod.zero_eq_mk]
    have hQ : quadraticAction Q C 0 0 = 0 := by
      funext i j
      simp [quadraticAction]
    have hC : cubicAction C 0 = 0 := by
      funext i j k
      simp [cubicAction]
    rw [hQ,hC]
  rw [hd]
  apply Prod.ext
  · funext i
    exact congrFun hz (.linear i)
  · apply Prod.ext
    · funext i j
      exact congrFun hz (.quadratic i j)
    · apply Prod.ext
      · funext i j k
        exact congrFun hz (.cubic i j k)
      · apply Prod.ext
        · funext i
          exact congrFun hz (.translation i)
        · funext i j
          exact congrFun hz (.rotation i j)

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


/-- The actual symmetric cubic map agrees with its full ordered coordinate
readout for equality, by multilinear expansion in the three basis vectors. -/
private lemma literal_eq_of_augmented_eq (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) (a b : Vec × Vec)
    (h : augmentedDifferential Q C d ell r s a = augmentedDifferential Q C d ell r s b) :
    literalAugmented Q C d ell r s a = literalAugmented Q C d ell r s b := by
  have hv (x : Vec × Vec) :
      augmentedDifferential Q C d ell r s x =
       ((literalAugmented Q C d ell r s x).1,
        (literalAugmented Q C d ell r s x).2.1,
        (fun i j k => (literalAugmented Q C d ell r s x).2.2.1
          (coordinateVector ∘ ![i,j,k])),
        (literalAugmented Q C d ell r s x).2.2.2) :=
    coordinate_readout Q C d ell r s x
  obtain ⟨ha,hb⟩ := a
  obtain ⟨hc,hd⟩ := b
  have hlin : (literalAugmented Q C d ell r s (ha,hb)).1 =
        (literalAugmented Q C d ell r s (hc,hd)).1 := by
    simpa only [hv] using congrArg Prod.fst h
  have hquad : (literalAugmented Q C d ell r s (ha,hb)).2.1 =
        (literalAugmented Q C d ell r s (hc,hd)).2.1 := by
    simpa only [hv] using congrArg (fun p => p.2.1) h
  have hphys : (literalAugmented Q C d ell r s (ha,hb)).2.2.2 =
        (literalAugmented Q C d ell r s (hc,hd)).2.2.2 := by
    simpa only [hv] using congrArg (fun p => p.2.2.2) h
  -- A continuous multilinear map allows expansion on basis tensors.
  let T (N' : Mat) : TensorSpace 3 :=
    ∑ i : Fin 3, C.val.compContinuousLinearMap
      (fun j => if j = i then PaperI.frameLinearMap N' else ContinuousLinearMap.id ℝ Vec)
  have hT (B : Mat) (v : Fin 3 → Vec) : T B v =
      ∑ l : Fin 3, C.val (Function.update v l (B *ᵥ v l)) := by
    simp only [T, ContinuousMultilinearMap.sum_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp [PaperI.frameLinearMap_apply]
    · simp [h, Function.update_of_ne h]
  have hTE : T (normalLinear r s hb) = T (normalLinear r s hd) := by
    apply tensor_eq_of_coordinates
    intro w
    simp only [hT]
    have hw : w = ![w 0,w 1,w 2] := by
      funext i
      fin_cases i <;> rfl
    have hsum (B : Mat) :
        (∑ l : Fin 3, C.val (Function.update (fun j => Pi.single (w j) (1 : ℝ)) l
          (B *ᵥ Pi.single (w l) 1))) = cubicAction C B (w 0) (w 1) (w 2) := by
      conv_lhs => rw [hw]
      exact cubic_insertions_basis B C (w 0) (w 1) (w 2)
    rw [hsum, hsum]
    have he := congrArg (fun p => p.2.2.1 (w 0) (w 1) (w 2)) h
    exact he
  have hcubic : (literalAugmented Q C d ell r s (ha,hb)).2.2.1 =
      (literalAugmented Q C d ell r s (hc,hd)).2.2.1 := by
    funext v
    exact ((hT _ v).symm.trans (congrArg (fun T : TensorSpace 3 => T v) hTE)).trans (hT _ v)
  exact Prod.ext hlin (Prod.ext hquad (Prod.ext hcubic hphys))

/-- On the compactified shape faces the ratios are independent coordinates. -/
def CompactShape (d : Vec) (r s : ℝ) : Prop :=
  0 ≤ d 0 ∧ d 0 ≤ d 1 ∧ d 1 ≤ d 2 ∧ d 2 ≤ 1 ∧
  0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ d 0 = r*d 1 ∧ d 1 = s*d 2

def MomentGap (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (r s g : ℝ) : Prop :=
  ∀ i j : Fin 3, i < j → jetMoment Q C i i - jetMoment Q C j j ≥
    g * (1 - (if i = 0 then if j = 1 then r else r*s else s)^2)

private def ratio {R : Type*} [CommRing R] (x : Coordinate → R) (i j : Fin 3) :=
  if i = 0 then if j = 1 then x .ratio12 else x .ratio12 * x .ratio23 else x .ratio23

private lemma ratio_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) (i j : Fin 3) :
    a (ratio x i j) = ratio (a ∘ x) i j := by
  by_cases hi : i = 0 <;> by_cases hj : j = 1 <;> simp [ratio, hi, hj, Function.comp_def]

private def unitEnergy {R : Type*} [CommRing R] (x : Coordinate → R) : R :=
  s2 (x ∘ Coordinate.translation) + s2 (x ∘ Coordinate.rotation)

private lemma unitEnergy_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) : a (unitEnergy x) = unitEnergy (a ∘ x) := by
  simp [unitEnergy, s2_map, Function.comp_def]

private def base (B : ℝ) : Set State :=
  {x | x ∈ Set.Icc (fun _ => -B) (fun _ => B) ∧
    0 ≤ x .invHeight ∧ x .invHeight ≤ 1 ∧ 0 ≤ x .threshold ∧ x .threshold ≤ 1 ∧
    CompactShape (x ∘ Coordinate.length) (x .ratio12) (x .ratio23) ∧
    PermInvariant (x ∘ Coordinate.quadratic) ∧ PermInvariant (x ∘ Coordinate.cubic) ∧
    s2 (x ∘ Coordinate.scaledLinear) ≤ 1 ∧ unitEnergy x = 1}

private def balanceEntry {R : Type*} [CommRing R] (x : Coordinate → R)
    (i j : Fin 3) : R :=
  m x i j + (if i = j then (x (.length i))^2 - 1 else 0)

private lemma balanceEntry_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) (i j : Fin 3) :
    a (balanceEntry x i j) = balanceEntry (a ∘ x) i j := by
  by_cases hij : i = j <;> simp [balanceEntry, m_map, hij, Function.comp_def]

private def Balance {R : Type*} [CommRing R] (s : R) (x : Coordinate → R) (h : Fin 3 → R) : R :=
  (x .threshold ^ 2 * s)^2 * s2 h -
  s2 (fun i => ∑ j, balanceEntry x i j * h j)

private lemma Balance_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (k : R) (x : Coordinate → R) (h : Fin 3 → R) :
    a (Balance k x h) = Balance (a k) (a ∘ x) (a ∘ h) := by
  simp [Balance, s2_map, balanceEntry_map, Function.comp_def]

private def Stopping {R : Type*} [CommRing R] (x : Coordinate → R) (h : Fin 3 → R) : R :=
  (∑ i, h i * (∑ j, (m x i j + if i = j then (x (.length i))^2 else 0) * h j)) - s2 h

private lemma Stopping_map {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S)
    (x : Coordinate → R) (h : Fin 3 → R) :
    a (Stopping x h) = Stopping (a ∘ x) (a ∘ h) := by
  unfold Stopping
  simp only [map_sub, s2_map, map_sum, map_mul, map_add, m_map, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij]

private def largeWindow (B : ℝ) : Set State :=
  base B ∩ {x | x .threshold ^ 2 ≤ s2 (x ∘ Coordinate.cubic) ∧
     ∀ h : Vec, 0 ≤ Balance (1/8 : ℝ) x h}

private def smallWindow (B c₀ : ℝ) : Set State :=
  base B ∩ {x | s2 (x ∘ Coordinate.cubic) ≤ (c₀ * x .invHeight)^2 ∧
    (∀ h : Vec, 0 ≤ Stopping x h) ∧
    (∀ i j : Fin 3, i ≠ j → m x i j = 0) ∧
    (∀ i j : Fin 3, i < j → x .threshold * (1 - (ratio x i j)^2) ≤
      m x i i - m x j j)}

private lemma balance_entry_pack (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d e h u : Vec) (r s t b : ℝ) :
    (fun i j => balanceEntry (pack Q C d e h u r s t b) i j) =
      (jetMoment Q C + diagonal d * diagonal d - 1 : Mat) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul_diagonal, balanceEntry, moment_pack]
  by_cases hij : i = j
  · subst j
    simp [pow_two, pack]
    ring
  · simp [hij, Matrix.diagonal_apply_ne, Matrix.one_apply_ne, pack]

private lemma balance_iff (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d e h u : Vec) (r s t b : ℝ) :
    (∀ v : Vec, 0 ≤ Balance (1/8 : ℝ) (pack Q C d e h u r s t b) v) ↔
      ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ b ^ 2 / 8 := by
  let A := jetMoment Q C + diagonal d * diagonal d - 1
  have hB (v : Vec) : Balance (1/8 : ℝ) (pack Q C d e h u r s t b) v =
      (b ^ 2 / 8)^2 * (coordinateL2Norm v)^2 - (coordinateL2Norm (A *ᵥ v))^2 := by
    have hv : (fun i => ∑ j, balanceEntry (pack Q C d e h u r s t b) i j * v j) =
        A *ᵥ v := by
      dsimp only [A]
      rw [← balance_entry_pack Q C d e h u r s t b]
      rfl
    rw [Balance, hv, coordinateL2Norm_sq, coordinateL2Norm_sq]
    simp [pack, s2, div_eq_mul_inv]
  have hb : 0 ≤ b ^ 2 / 8 := by positivity
  have hn (v : Vec) : 0 ≤ b ^ 2 / 8 * coordinateL2Norm v :=
    mul_nonneg hb (coordinateL2Norm_nonneg _)
  have he : (∀ v : Vec, coordinateL2Norm (A *ᵥ v) ≤ b^2 / 8 * coordinateL2Norm v) ↔
       ‖A‖ ≤ b ^ 2 / 8 := by
    rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hb]
    constructor
    · intro H v
      simpa only [coordinateL2Norm_eq_norm, Matrix.toEuclideanLin_apply,
        LinearEquiv.coe_trans, Function.comp_apply, LinearMap.coe_toContinuousLinearMap]
        using H (WithLp.equiv 2 _ v)
    · intro H v
      simpa only [coordinateL2Norm_eq_norm, Matrix.toEuclideanLin_apply,
        LinearEquiv.coe_trans, Function.comp_apply, LinearMap.coe_toContinuousLinearMap]
        using H ((WithLp.equiv 2 _).symm v)
  change _ ↔ ‖A‖ ≤ _
  rw [← he]
  constructor
  · intro H v
    specialize H v
    rw [hB] at H
    apply le_of_not_gt
    intro hc
    have hsq : (b^2/8*coordinateL2Norm v)^2 < (coordinateL2Norm (A *ᵥ v))^2 :=
      (sq_lt_sq₀ (hn v) (coordinateL2Norm_nonneg _)).2 hc
    rw [mul_pow] at hsq
    linarith
  · intro H v
    rw [hB]
    have hsq := pow_le_pow_left₀ (coordinateL2Norm_nonneg _) (H v) 2
    rw [mul_pow] at hsq
    linarith

private lemma stopping_iff (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d e h u : Vec) (r s t b : ℝ) :
    (∀ v : Vec, 0 ≤ Stopping (pack Q C d e h u r s t b) v) ↔ momentStop Q C d := by
  simp only [Stopping, momentStop, s2, vectorSquare, sub_nonneg, dotProduct, Matrix.mulVec,
    Matrix.add_apply, Matrix.diagonal_mul_diagonal]
  refine forall_congr' (fun v => ?_)
  have e : (∑ i, v i * (∑ j, (m (pack Q C d e h u r s t b) i j +
      if i = j then (pack Q C d e h u r s t b (.length i))^2 else 0) * v j)) =
      ∑ i, v i * ∑ j, (jetMoment Q C i j + diagonal (fun i => d i*d i) i j) * v j := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [moment_pack]
    by_cases hij : i = j
    · subst j
      simp [pack, pow_two]
    · simp [hij, Matrix.diagonal_apply_ne]
  rw [e]

private def signedLe {I K : Type*} (p : K → MvPolynomial I ℝ) : Set (I → ℝ) :=
  {x | ∀ i, 0 ≤ MvPolynomial.eval x (p i)}

private def signedEq {I K : Type*} (p : K → MvPolynomial I ℝ) : Set (I → ℝ) :=
  {x | ∀ i, MvPolynomial.eval x (p i) = 0}

private lemma signedLe_closed {K : Type*} (p : K → P) : IsClosed (signedLe p) := by
  rw [show signedLe p = ⋂ i : K, {x | 0 ≤ MvPolynomial.eval x (p i)} by ext; simp only [signedLe, Set.mem_iInter, Set.mem_setOf_eq] ]
  exact isClosed_iInter (fun i => isClosed_le (continuous_const (y := (0:ℝ))) (p i).continuous_eval)

private lemma signedEq_closed {K : Type*} (p : K → P) : IsClosed (signedEq p) := by
  rw [show signedEq p = ⋂ i : K, {x | MvPolynomial.eval x (p i) = 0} by ext; simp only [signedEq, Set.mem_iInter, Set.mem_setOf_eq] ]
  exact isClosed_iInter (fun i => isClosed_eq (p i).continuous_eval continuous_const)

private lemma signedLe_def {I K : Type*} [Finite I] [Fintype K] (p : K → MvPolynomial I ℝ) :
    (Set.univ : Set ℝ).Definable Language.ring (signedLe p) :=
  realDefinable_finite_all (fun i => realPolynomial_nonneg_definable (p i))

private lemma signedEq_def {K : Type} [Fintype K] (p : K → P) :
    (Set.univ : Set ℝ).Definable Language.ring (signedEq p) :=
  realDefinable_finite_all (fun i => realPolynomial_zero_definable (p i))

private def baseLe : Fin 13 → P := ![X .invHeight, 1-X .invHeight,
  X .threshold, 1-X .threshold,
  X (.length 0), X (.length 1)-X (.length 0), X (.length 2)-X (.length 1), 1-X (.length 2),
  X .ratio12, 1-X .ratio12, X .ratio23, 1-X .ratio23, 1-s2 (X ∘ Coordinate.scaledLinear)]

private def baseEq : Fin 3 → P :=
  ![X (.length 0) - X .ratio12 * X (.length 1),
    X (.length 1) - X .ratio23 * X (.length 2), unitEnergy X - 1]

private def symmetryPoly (k : ℕ) (e : (Fin k → Fin 3) → Coordinate)
    (i : (Fin k → Fin 3) × Equiv.Perm (Fin k)) : P := X (e (i.1 ∘ i.2)) - X (e i.1)

private def boxLe (B : ℝ) : Coordinate × Bool → P :=
  fun ⟨i,dir⟩ => if dir then MvPolynomial.C B - X i else X i + MvPolynomial.C B

private lemma base_poly (B : ℝ) :
    base B = (signedLe (boxLe B) ∩ signedLe baseLe) ∩
      (signedEq baseEq ∩ (signedEq (symmetryPoly 2 Coordinate.quadratic) ∩
        signedEq (symmetryPoly 3 Coordinate.cubic))) := by
  ext x
  have hb : x ∈ (signedLe (boxLe B)) ↔ x ∈ Set.Icc (fun _ => -B) (fun _ => B) := by
    change (∀ j : Coordinate × Bool, 0 ≤ MvPolynomial.eval x (boxLe B j)) ↔ _
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro i
        have hh := h (i,false)
        simp [boxLe] at hh
        change -B ≤ x i
        linarith
      · intro i
        have hh := h (i,true)
        simp [boxLe] at hh
        change x i ≤ B
        linarith
    · intro h
      rintro ⟨i,j⟩
      cases j
      · have hh : -B ≤ x i := h.1 i
        simp [boxLe]
        linarith
      · have hh : x i ≤ B := h.2 i
        simp [boxLe]
        linarith
  simp only [base, Set.mem_setOf_eq, Set.mem_inter_iff, hb]
  change _ ↔ (_ ∧ (∀ i : Fin 13, 0 ≤ MvPolynomial.eval x (baseLe i))) ∧
    ((∀ i : Fin 3, MvPolynomial.eval x (baseEq i) = 0) ∧
      (∀ i, MvPolynomial.eval x (symmetryPoly 2 Coordinate.quadratic i) = 0) ∧
      (∀ i, MvPolynomial.eval x (symmetryPoly 3 Coordinate.cubic i) = 0))
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
    baseLe, baseEq, Matrix.cons_val_zero, Matrix.cons_val_succ,
    map_add, map_mul, map_sub, map_one, s2_eval, unitEnergy_map, MvPolynomial.eval_X,
    variables_eval, sub_nonneg, sub_eq_zero]
  simp only [symmetryPoly, map_sub, MvPolynomial.eval_X, Prod.forall, sub_eq_zero,
    CompactShape, PermInvariant, Function.comp_apply]
  tauto

private lemma base_closed (B : ℝ) : IsClosed (base B) := by
  rw [base_poly]
  exact ((signedLe_closed _).inter (signedLe_closed _)).inter
    ((signedEq_closed _).inter ((signedEq_closed _).inter (signedEq_closed _)))

private lemma base_def (B : ℝ) : (Set.univ : Set ℝ).Definable Language.ring (base B) := by
  rw [base_poly]
  exact ((signedLe_def _).inter (signedLe_def _)).inter
    ((signedEq_def _).inter ((signedEq_def _).inter (signedEq_def _)))

private def largeNorm : P := s2 (X ∘ Coordinate.cubic) - X .threshold^2

private def smallNorm (a : ℝ) : P := (MvPolynomial.C a * X .invHeight)^2 - s2 (X ∘ Coordinate.cubic)

private abbrev SignedVars := Coordinate ⊕ Fin 3
private def stateVars : Coordinate → MvPolynomial SignedVars ℝ := MvPolynomial.X ∘ Sum.inl
private def vecVars : Fin 3 → MvPolynomial SignedVars ℝ := MvPolynomial.X ∘ Sum.inr

private lemma largeClosed (B : ℝ) : IsClosed (largeWindow B) := by
  apply (base_closed B).inter
  rw [Set.setOf_and]
  apply IsClosed.inter
  · have h := isClosed_le (continuous_const (y := (0:ℝ))) largeNorm.continuous_eval
    simpa only [largeNorm, map_sub, map_pow, MvPolynomial.eval_X, s2_eval,
      variables_eval, sub_nonneg] using h
  · rw [show {x : State | ∀ h : Vec, 0 ≤ Balance (1/8 : ℝ) x h} =
        ⋂ h : Vec, {x : State | 0 ≤ Balance (1/8 : ℝ) x h} by ext; simp]
    exact isClosed_iInter (fun h => by
      have hd := isClosed_le (continuous_const (y := (0:ℝ)))
        (Balance (MvPolynomial.C (1/8 : ℝ)) X (fun i => MvPolynomial.C (h i))).continuous_eval
      have he (x : State) :
          MvPolynomial.eval x (Balance (MvPolynomial.C (1/8 : ℝ)) X (fun i => MvPolynomial.C (h i))) =
            Balance (1/8 : ℝ) x h := by
        rw [Balance_map, variables_eval]
        simp [Function.comp_def]
      simpa only [he] using hd)

private lemma largeDef (B : ℝ) :
    (Set.univ : Set ℝ).Definable Language.ring (largeWindow B) := by
  apply (base_def B).inter
  rw [Set.setOf_and]
  apply Set.Definable.inter
  · simpa only [largeNorm, map_sub, map_pow, MvPolynomial.eval_X, s2_eval,
      variables_eval, sub_nonneg] using realPolynomial_nonneg_definable largeNorm
  · let p : MvPolynomial SignedVars ℝ := Balance (MvPolynomial.C (1/8 : ℝ)) stateVars vecVars
    have hp := realDefinable_forall (realPolynomial_nonneg_definable p)
    simpa only [p, Balance_map, MvPolynomial.eval_C, stateVars, vecVars, Function.comp_def,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr] using hp

private def gapPoly (i j : Fin 3) : P := m X i i - m X j j - X .threshold*(1-(ratio X i j)^2)

private lemma smallClosed (B a : ℝ) : IsClosed (smallWindow B a) := by
  apply (base_closed B).inter
  simp only [Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · simpa only [smallNorm, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      s2_eval, variables_eval, sub_nonneg] using
      isClosed_le (continuous_const (y := (0:ℝ))) (smallNorm a).continuous_eval
  · rw [show {x : State | ∀ h : Vec, 0 ≤ Stopping x h} =
        ⋂ h : Vec, {x : State | 0 ≤ Stopping x h} by ext; simp]
    exact isClosed_iInter (fun h => by
      have hd := isClosed_le (continuous_const (y := (0:ℝ))) (Stopping X (fun i => MvPolynomial.C (h i))).continuous_eval
      have he (x : State) :
          MvPolynomial.eval x (Stopping X (fun i => MvPolynomial.C (h i))) = Stopping x h := by
        rw [Stopping_map, variables_eval]
        simp [Function.comp_def]
      simpa only [he] using hd)
  · rw [show {x : State | ∀ i j, i ≠ j → m x i j = 0} =
        ⋂ (i : Fin 3) (j : Fin 3) (_ : i ≠ j), {x : State | m x i j = 0} by ext; simp]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ => by
      simpa only [m_map, variables_eval] using isClosed_eq (m X i j).continuous_eval continuous_const)))
  · rw [show {x : State | ∀ i j, i < j →
        x .threshold * (1 - ratio x i j ^ 2) ≤ m x i i - m x j j} =
        ⋂ (i : Fin 3) (j : Fin 3) (_ : i < j),
          {x : State | x .threshold * (1 - ratio x i j ^ 2) ≤ m x i i - m x j j} by ext; simp]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ => by
      simpa only [gapPoly, map_sub, map_mul, map_one, map_pow, MvPolynomial.eval_X, m_map,
        ratio_map, variables_eval, sub_nonneg] using isClosed_le (continuous_const (y := (0:ℝ))) (gapPoly i j).continuous_eval)))

private lemma smallDef (B a : ℝ) :
    (Set.univ : Set ℝ).Definable Language.ring (smallWindow B a) := by
  apply (base_def B).inter
  simp only [Set.setOf_and]
  refine Set.Definable.inter ?_ (Set.Definable.inter ?_ (Set.Definable.inter ?_ ?_))
  · simpa only [smallNorm, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      s2_eval, variables_eval, sub_nonneg] using
      realPolynomial_nonneg_definable (smallNorm a)
  · let p : MvPolynomial SignedVars ℝ := Stopping stateVars vecVars
    have hp := realDefinable_forall (realPolynomial_nonneg_definable p)
    simpa only [p, Stopping_map, stateVars, vecVars, Function.comp_def,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr] using hp
  · let p : Fin 3 × Fin 3 → P := fun ij => if ij.1 ≠ ij.2 then m X ij.1 ij.2 else 0
    have hm := signedEq_def p
    convert hm using 1
    ext x
    simp only [Set.mem_setOf_eq, signedEq, Prod.forall, p]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases h : i ≠ j <;> simp [h, m_map, variables_eval]
  · let p : Fin 3 × Fin 3 → P := fun ij => if ij.1 < ij.2 then gapPoly ij.1 ij.2 else 0
    have hm := signedLe_def p
    convert hm using 1
    ext x
    simp only [Set.mem_setOf_eq, signedLe, Prod.forall, p]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases h : i < j
    · simp only [h, ↓reduceIte, true_implies] 
      simp only [gapPoly, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X, m_map,
        ratio_map, variables_eval, sub_nonneg]
    · simp [h]

private lemma largeCompact (B : ℝ) : IsCompact (largeWindow B) :=
  isCompact_Icc.of_isClosed_subset (largeClosed B) (fun _ h => h.1.1)

private lemma smallCompact (B a : ℝ) : IsCompact (smallWindow B a) :=
  isCompact_Icc.of_isClosed_subset (smallClosed B a) (fun _ h => h.1.1)

private lemma s2_eq_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) (h : s2 v = 0) :
    v = 0 := by
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg (v i))).mp h i (Finset.mem_univ i)
  change v i = 0
  nlinarith

private lemma ray_zero_contradiction (x : State) {B : ℝ} (hx : x ∈ base B)
    (ht : 0 < x .invHeight)
    (hQ : PermInvariant (x ∘ Coordinate.quadratic))
    (hC : PermInvariant (x ∘ Coordinate.cubic))
    (hj : Function.Injective (literalAugmented (tensorOf _ hQ) (tensorOf _ hC)
      (x ∘ Coordinate.length) ((x .invHeight)⁻¹ • (x ∘ Coordinate.scaledLinear))
      (x .ratio12) (x .ratio23)))
    (hzero : MvPolynomial.eval x rayEnergy = 0) : False := by
  let Q := tensorOf _ hQ
  let C := tensorOf _ hC
  let d := x ∘ Coordinate.length
  let ell := (x .invHeight)⁻¹ • (x ∘ Coordinate.scaledLinear)
  let h := x ∘ Coordinate.translation
  let u := x ∘ Coordinate.rotation
  have he : (x .invHeight) • ell = x ∘ Coordinate.scaledLinear := by
    rw [show ell = (x .invHeight)⁻¹ • (x ∘ Coordinate.scaledLinear) from rfl,
      smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hp : pack Q C d ((x .invHeight) • ell) h u (x .ratio12) (x .ratio23)
        (x .invHeight) (x .threshold) = x := by
    rw [he]
    exact pack_tensors x hQ hC
  have hs := scale_ray Q C d ell h u (x .ratio12) (x .ratio23) (x .invHeight) (x .threshold)
  rw [hp] at hs
  rw [eval_rayEnergy, hs] at hzero
  have hz := s2_eq_zero _ hzero
  have hr : outputCoordinates Q C d ell (x .ratio12) (x .ratio23) h u = 0 :=
    (smul_eq_zero.mp hz).resolve_left ht.ne'
  have hf := literal_eq_of_augmented_eq _ _ _ _ _ _ _ _ (output_zero _ _ _ _ _ _ _ _ hr)
  have hpzero : (h,u) = (0,0) := hj hf
  have hh := congrArg Prod.fst hpzero
  have hu := congrArg Prod.snd hpzero
  have hunit : s2 h + s2 u = 1 := hx.2.2.2.2.2.2.2.2.2
  change h = 0 at hh
  change u = 0 at hu
  simp [hh, hu, s2] at hunit

private lemma base_pos {B : ℝ} {x : State} (hh : x ∈ base B)
    (hn : MvPolynomial.eval x problemSize ≠ 0) :
    0 < x .invHeight ∧ 0 < x .threshold := by
  rw [eval_problemSize] at hn
  have ht : x .invHeight ≠ 0 := fun h => hn (by rw [h,zero_mul])
  have hb : x .threshold ≠ 0 := fun h => hn (by rw [h,mul_zero])
  exact ⟨lt_of_le_of_ne hh.2.1 ht.symm, lt_of_le_of_ne hh.2.2.2.1 hb.symm⟩

private lemma large_zero (B : ℝ) (x : State) (hx : x ∈ largeWindow B)
    (hzero : MvPolynomial.eval x rayEnergy = 0) :
    MvPolynomial.eval x problemSize = 0 := by
  by_contra hn
  obtain ⟨ht,hb⟩ := base_pos hx.1 hn
  obtain ⟨_,_,ht1,_,hb1,hd,hQ,hC,_,_⟩ := hx.1
  let Q := tensorOf _ hQ
  let C := tensorOf _ hC
  let d := x ∘ Coordinate.length
  let ell := (x .invHeight)⁻¹ • (x ∘ Coordinate.scaledLinear)
  let h := x ∘ Coordinate.translation
  let u := x ∘ Coordinate.rotation
  have hp : pack Q C d (x ∘ Coordinate.scaledLinear) h u
      (x .ratio12) (x .ratio23) (x .invHeight) (x .threshold) = x := pack_tensors x hQ hC
  have hbal := hx.2.2
  rw [← hp] at hbal
  have hbal' := (balance_iff Q C d _ h u _ _ _ _).mp hbal
  have hCnorm : tensorHSNorm C.val ^ 2 = s2 (x ∘ Coordinate.cubic) := by
    rw [tensorHSNorm_sq]
    simp only [C, tensorOf_coords, s2]
  have hCbound : 2 * (x .threshold ^ 2 / 8) < tensorHSNorm C.val ^ 2 := by
    rw [hCnorm]
    nlinarith [hx.2.1, sq_pos_of_pos hb]
  have hε : (x .threshold ^ 2 / 8) < 1 := by
    have hpow := pow_le_one₀ hb.le hb1 (n := 2)
    linarith
  obtain ⟨hd0,hd1,hd2,hd3,hr0,hr1,hs0,hs1,he0,he1⟩ := hd
  apply ray_zero_contradiction x hx.1 ht hQ hC _ hzero
  exact PaperII.CubicComplement.non_small_cubic_tensor Q C d ell _ _ _
    hd0 hd1 hd2 hd3 hr0 hr1 hs0 hs1 he0 he1 hbal' hε hCbound

private lemma small_zero {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hsmall : ∀ (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell : Vec) (r s g : ℝ),
      CompactShape d r s → 0 < g → tensorHSNorm C.val ≤ c₀ →
      tensorHSNorm C.val * physicalEuclideanNorm ell ≤ c₀ → momentStop Q C d →
      (∀ i j : Fin 3, i ≠ j → jetMoment Q C i j = 0) → MomentGap Q C r s g →
      Function.Injective (literalAugmented Q C d ell r s))
    (B : ℝ) (x : State) (hx : x ∈ smallWindow B c₀)
    (hzero : MvPolynomial.eval x rayEnergy = 0) :
    MvPolynomial.eval x problemSize = 0 := by
  by_contra hn
  obtain ⟨ht,hb⟩ := base_pos hx.1 hn
  obtain ⟨_,_,ht1,_,_,hd,hQ,hC,he,_⟩ := hx.1
  let Q := tensorOf _ hQ
  let C := tensorOf _ hC
  let d := x ∘ Coordinate.length
  let ell := (x .invHeight)⁻¹ • (x ∘ Coordinate.scaledLinear)
  let h := x ∘ Coordinate.translation
  let u := x ∘ Coordinate.rotation
  have hp : pack Q C d (x ∘ Coordinate.scaledLinear) h u
      (x .ratio12) (x .ratio23) (x .invHeight) (x .threshold) = x := pack_tensors x hQ hC
  have hstop : momentStop Q C d := by
    have hs := hx.2.2.1
    rw [← hp] at hs
    exact (stopping_iff _ _ _ _ _ _ _ _ _ _).mp hs
  have hdiag (i j : Fin 3) (hij : i ≠ j) :
      jetMoment Q C i j = 0 := by
    rw [← moment_pack Q C d (x ∘ Coordinate.scaledLinear) h u
       (x .ratio12) (x .ratio23) (x .invHeight) (x .threshold), hp]
    exact hx.2.2.2.1 i j hij
  have hgap : MomentGap Q C (x .ratio12) (x .ratio23) (x .threshold) := by
    intro i j hij
    rw [← moment_pack Q C d (x ∘ Coordinate.scaledLinear) h u
       (x .ratio12) (x .ratio23) (x .invHeight) (x .threshold),
       ← moment_pack Q C d (x ∘ Coordinate.scaledLinear) h u
       (x .ratio12) (x .ratio23) (x .invHeight) (x .threshold), hp]
    exact hx.2.2.2.2 i j hij
  have hCnorm : tensorHSNorm C.val ^ 2 = s2 (x ∘ Coordinate.cubic) := by
    rw [tensorHSNorm_sq]
    simp only [C, tensorOf_coords, s2]
  have hCsmall : tensorHSNorm C.val ≤ c₀ * x .invHeight := by
    have h := hx.2.1
    rw [← hCnorm] at h
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) h
  have hE : coordinateL2Norm (x ∘ Coordinate.scaledLinear) ≤ 1 := by
    unfold s2 at he
    rw [← coordinateL2Norm_sq] at he
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by norm_num)
      (show coordinateL2Norm (x ∘ Coordinate.scaledLinear)^2 ≤ (1:ℝ)^2 by simpa using he)
  have hEll : physicalEuclideanNorm ell ≤ (x .invHeight)⁻¹ := by
    rw [physicalEuclideanNorm, show ell = (x .invHeight)⁻¹ • (x ∘ Coordinate.scaledLinear) from rfl,
      coordinateL2Norm_smul, abs_of_pos (inv_pos.mpr ht)]
    simpa using mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr ht.le)
  have hCe : tensorHSNorm C.val * physicalEuclideanNorm ell ≤ c₀ := by
    calc
      _ ≤ (c₀ * x .invHeight) * (x .invHeight)⁻¹ :=
        mul_le_mul hCsmall hEll (physicalEuclideanNorm_nonneg _) (by positivity)
      _ = c₀ := mul_inv_cancel_right₀ ht.ne' _
  apply ray_zero_contradiction x hx.1 ht hQ hC _ hzero
  exact hsmall Q C d ell _ _ _ hd hb
    (hCsmall.trans (mul_le_of_le_one_right hc₀.le ht1)) hCe hstop hdiag hgap

private lemma input_norm_bound (h u : Vec) (v : Dir → ℝ) (hv : v = inputCoordinates h u) :
    coordinateL2Norm v ^ 2 = s2 h + s2 u := by
  subst v
  rw [coordinateL2Norm_sq, Fintype.sum_prod_type]
  have eq : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [eq, Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton]
  rfl

private lemma packed_base (B : ℝ) (hB : 1 ≤ B)
    (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d e h u : Vec)
    (r s t b : ℝ) (hQ : tensorHSNorm Q.val ≤ B) (hC : tensorHSNorm C.val ≤ B)
    (hshape : CompactShape d r s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (he : coordinateL2Norm e ≤ 1) (hu : coordinateL2Norm (inputCoordinates h u) = 1) :
    pack Q C d e h u r s t b ∈ base B := by
  have hs : s2 h + s2 u = 1 := by
    rw [← input_norm_bound h u _ rfl,hu]
    norm_num
  have he' : s2 e ≤ 1 := by
    simpa [coordinateL2Norm_sq,s2] using pow_le_pow_left₀ (coordinateL2Norm_nonneg e) he 2
  refine ⟨?_, ht0, ht1, hb0, hb1, hshape, coords_invariant Q, coords_invariant C, he', hs⟩
  have hd (i : Fin 3) : 0 ≤ d i ∧ d i ≤ 1 := by
    obtain ⟨h0,h01,h12,h2,_⟩ := hshape
    fin_cases i
    · exact ⟨h0,h01.trans (h12.trans h2)⟩
    · exact ⟨h0.trans h01,h12.trans h2⟩
    · exact ⟨h0.trans (h01.trans h12),h2⟩
  obtain ⟨_,_,_,_,hr0,hr1,hs0,hs1,_,_⟩ := hshape
  refine ⟨?_,?_⟩ <;> intro i
  all_goals
    have hi : |pack Q C d e h u r s t b i| ≤ B := by
      rcases i with i | i | i | i | i | i | i
      · exact (tensorEntry_square_bound _ _).trans hQ
      · exact (tensorEntry_square_bound _ _).trans hC
      · change |d i| ≤ B
        rw [abs_of_nonneg (hd i).1]
        exact (hd i).2.trans hB
      · exact (vecEntry_bound e i).trans (he.trans hB)
      · have hh := vecEntry_bound (inputCoordinates h u) (false,i)
        rw [hu] at hh
        exact hh.trans hB
      · have hh := vecEntry_bound (inputCoordinates h u) (true,i)
        rw [hu] at hh
        exact hh.trans hB
      · fin_cases i
        · change |r| ≤ B
          rw [abs_of_nonneg hr0]
          exact hr1.trans hB
        · change |s| ≤ B
          rw [abs_of_nonneg hs0]
          exact hs1.trans hB
        · change |t| ≤ B
          rw [abs_of_nonneg ht0]
          exact ht1.trans hB
        · change |b| ≤ B
          rw [abs_of_nonneg hb0]
          exact hb1.trans hB
  · exact (abs_le.mp hi).1
  · exact (abs_le.mp hi).2

private lemma specialized_estimate (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell h u : Vec) (r s t b : ℝ) (A : ℕ) (D : ℝ) (hD : 0 < D)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hbound : |MvPolynomial.eval (pack Q C d (t • ell) h u r s t b) problemSize| ^ A ≤
      D * |MvPolynomial.eval (pack Q C d (t • ell) h u r s t b) rayEnergy|) :
    (max 1 D)⁻¹ * (t*b)^A ≤ coordinateL2Norm (outputCoordinates Q C d ell r s h u) := by
  let R := coordinateL2Norm (outputCoordinates Q C d ell r s h u)
  let z := (t*b)^A
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := pow_le_one₀ (mul_nonneg ht0 hb0)
    (by simpa using mul_le_mul ht1 hb1 hb0 (show (0:ℝ) ≤ 1 by norm_num))
  have hE : MvPolynomial.eval (pack Q C d (t • ell) h u r s t b) rayEnergy = (t*R)^2 := by
    rw [eval_rayEnergy, scale_ray, s2, ← coordinateL2Norm_sq, coordinateL2Norm_smul, abs_of_nonneg ht0]
  have hZ : MvPolynomial.eval (pack Q C d (t • ell) h u r s t b) problemSize = t*b :=
    eval_problemSize _
  rw [hZ, hE, abs_of_nonneg (mul_nonneg ht0 hb0), abs_of_nonneg (sq_nonneg _)] at hbound
  have h0 : 0 ≤ R := coordinateL2Norm_nonneg _
  have h1 : (t*R)^2 ≤ R^2 := pow_le_pow_left₀ (mul_nonneg ht0 h0)
    (mul_le_of_le_one_left h0 ht1) 2
  have h2 : z ≤ D*R^2 := hbound.trans (mul_le_mul_of_nonneg_left h1 hD.le)
  change (max 1 D)⁻¹ * z ≤ R
  have hmax : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  rw [← div_eq_inv_mul, div_le_iff₀ hmax]
  by_cases hR : R ≤ 1
  · have hs : R ^ 2 ≤ R := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr hR)]
    exact h2.trans ((mul_le_mul_of_nonneg_left hs hD.le).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) D) h0))
  · have hh : 1 ≤ R := le_of_not_ge hR
    have h : (1:ℝ) * 1 ≤ R * max 1 D :=
      mul_le_mul hh (le_max_left (1:ℝ) D) zero_le_one h0
    exact hz1.trans (by simpa only [mul_one] using h)

/-- The smallest singular value in the Euclidean variational convention,
with all the physical outputs and all ordered tensor components. -/
def leastAugmentedSingularValue (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s : ℝ) : ℝ :=
  sInf ((fun v : Dir → ℝ => coordinateL2Norm (outputCoordinates Q C d ell r s
    (fun i => v (false,i)) (fun i => v (true,i)))) '' {v | coordinateL2Norm v = 1})

private lemma leastAugmentedSingularValue_ge (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell : Vec) (r s b : ℝ)
    (h : ∀ h u : Vec, coordinateL2Norm (inputCoordinates h u) = 1 →
      b ≤ coordinateL2Norm (outputCoordinates Q C d ell r s h u)) :
    b ≤ leastAugmentedSingularValue Q C d ell r s := by
  unfold leastAugmentedSingularValue
  let v : Dir → ℝ := Pi.single (false,0) 1
  have hv : coordinateL2Norm v = 1 := by simp [coordinateL2Norm, v, Pi.single_apply]
  have hne :
      ((fun v : Dir → ℝ => coordinateL2Norm (outputCoordinates Q C d ell r s
        (fun i => v (false,i)) (fun i => v (true,i)))) '' {v | coordinateL2Norm v = 1}).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ hv⟩
  apply le_csInf hne
  rintro _ ⟨v', hv', rfl⟩
  have he : inputCoordinates (fun i => v' (false,i)) (fun i => v' (true,i)) = v' := by
    funext j
    obtain ⟨a,i⟩ := j
    cases a <;> rfl
  exact h _ _ (he ▸ hv')

private lemma inv_height (H : ℝ) (hH : 1 ≤ H) (ell : Vec)
    (hl : physicalEuclideanNorm ell ≤ H) :
    0 < H⁻¹ ∧ H⁻¹ ≤ 1 ∧ coordinateL2Norm (H⁻¹ • ell) ≤ 1 := by
  have h0 : 0 < H := zero_lt_one.trans_le hH
  refine ⟨inv_pos.mpr h0, inv_le_one_of_one_le₀ hH,?_⟩
  rw [coordinateL2Norm_smul, abs_of_pos (inv_pos.mpr h0)]
  exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr h0.le)).trans_eq
    (inv_mul_cancel₀ h0.ne')

private lemma largeMember (B : ℝ) (hB : 1 ≤ B) (Q : SymmetricTensor 2)
    (C : SymmetricTensor 3) (d e h u : Vec) (r s t b : ℝ)
    (hQ : tensorHSNorm Q.val ≤ B) (hC : tensorHSNorm C.val ≤ B)
    (hshape : CompactShape d r s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (he : coordinateL2Norm e ≤ 1) (hu : coordinateL2Norm (inputCoordinates h u) = 1)
    (hClo : b ≤ tensorHSNorm C.val)
    (hbal : ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ b ^ 2 / 8) :
    pack Q C d e h u r s t b ∈ largeWindow B := by
  refine ⟨packed_base B hB Q C d e h u r s t b hQ hC hshape ht0 ht1 hb0 hb1 he hu, ?_, ?_⟩
  · have hh := pow_le_pow_left₀ hb0 hClo 2
    rwa [tensorHSNorm_sq] at hh
  · exact (balance_iff _ _ _ _ _ _ _ _ _ _).mpr hbal

private lemma smallMember (B c₀ : ℝ) (hB : 1 ≤ B) (Q : SymmetricTensor 2)
    (C : SymmetricTensor 3) (d e h u : Vec) (r s t b : ℝ)
    (hQ : tensorHSNorm Q.val ≤ B) (hC : tensorHSNorm C.val ≤ B)
    (hshape : CompactShape d r s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (he : coordinateL2Norm e ≤ 1) (hu : coordinateL2Norm (inputCoordinates h u) = 1)
    (hCsm : tensorHSNorm C.val ≤ c₀*t)
    (hstop : momentStop Q C d)
    (hdiag : ∀ i j : Fin 3, i ≠ j → jetMoment Q C i j = 0) (hgap : MomentGap Q C r s b) :
    pack Q C d e h u r s t b ∈ smallWindow B c₀ := by
  refine ⟨packed_base B hB Q C d e h u r s t b hQ hC hshape ht0 ht1 hb0 hb1 he hu,
    ?_, (stopping_iff _ _ _ _ _ _ _ _ _ _).mpr hstop, ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (tensorHSNorm_nonneg C.val) hCsm 2
    rwa [tensorHSNorm_sq] at hh
  · intro i j hij
    rw [moment_pack]
    exact hdiag i j hij
  · intro i j hij
    rw [moment_pack, moment_pack]
    exact hgap i j hij

/-- Whole Paper II proposition II419–431. The constant (c₀) is any
constant supplied by the preceding exact small-cubic kernel lemma. -/
theorem polynomial_dependence_on_thresholds (hQE : PublishedRealSemialgebraicity)
    (hLoj : PublishedCompactLojasiewicz) (Cstar : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (a : ℝ) (A₂ A₃ : ℕ), 0 < a ∧ 0 < A₂ ∧ 0 < A₃ ∧
    ∀ (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell : Vec) (r s H : ℝ),
      tensorHSNorm Q.val + tensorHSNorm C.val ≤ Cstar →
      CompactShape d r s → 1 ≤ H → physicalEuclideanNorm ell ≤ H →
      (∀ η : ℝ, 0 < η → η ≤ 1 → η ≤ tensorHSNorm C.val →
        ‖jetMoment Q C + diagonal d * diagonal d - 1‖ ≤ η^2/8 →
        a*(η/H)^A₂ ≤ leastAugmentedSingularValue Q C d ell r s) ∧
      (∀ g : ℝ, 0 < g → g ≤ 1 → tensorHSNorm C.val ≤ c₀/H → momentStop Q C d →
        (∀ i j : Fin 3, i ≠ j → jetMoment Q C i j = 0) → MomentGap Q C r s g →
        a*(g/H)^A₃ ≤ leastAugmentedSingularValue Q C d ell r s) := by
  obtain ⟨c₀,hc₀,hsm⟩ := small_cubic_tensor_and_small_linear_product
  have hk (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d ell : Vec) (r s g : ℝ) :
      CompactShape d r s → 0 < g → tensorHSNorm C.val ≤ c₀ →
      tensorHSNorm C.val * physicalEuclideanNorm ell ≤ c₀ → momentStop Q C d →
      (∀ i j : Fin 3, i ≠ j → jetMoment Q C i j = 0) → MomentGap Q C r s g →
      Function.Injective (literalAugmented Q C d ell r s) := by
    rintro ⟨hd0,hd1,hd2,hd3,hr0,hr1,hs0,hs1,he0,he1⟩
    exact hsm Q C d ell r s g hd0 hd1 hd2 hd3 hr0 hr1 hs0 hs1 he0 he1
  let B := max 1 Cstar
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨A₂,D₂,h₂,hD₂,hbig⟩ := hLoj (largeWindow B) (largeCompact B)
    (hQE.finite_sign_description _ (largeDef B)) rayEnergy problemSize (large_zero B)
  obtain ⟨A₃,D₃,h₃,hD₃,hsma⟩ := hLoj (smallWindow B c₀) (smallCompact B c₀)
    (hQE.finite_sign_description _ (smallDef B c₀)) rayEnergy problemSize (small_zero hc₀ hk B)
  let a := min (max 1 D₂)⁻¹ (max 1 D₃)⁻¹
  have ha : 0 < a := lt_min
    (inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)))
    (inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)))
  refine ⟨c₀,hc₀,a,A₂,A₃,ha,h₂,h₃,?_⟩
  intro Q C d ell r s H hjet hshape hH hl
  have hQ : tensorHSNorm Q.val ≤ B :=
    (le_add_of_nonneg_right (tensorHSNorm_nonneg C.val)).trans (hjet.trans (le_max_right _ _))
  have hC : tensorHSNorm C.val ≤ B :=
    (le_add_of_nonneg_left (tensorHSNorm_nonneg Q.val)).trans (hjet.trans (le_max_right _ _))
  obtain ⟨ht,ht1,he⟩ := inv_height H hH ell hl
  constructor
  · intro η hη hη1 hClo hbal
    apply leastAugmentedSingularValue_ge
    intro h u hu
    have hb := hbig _
      (largeMember B hB Q C d (H⁻¹ • ell) h u r s H⁻¹ η hQ hC hshape ht.le ht1
        hη.le hη1 he hu hClo hbal)
    have hs := specialized_estimate Q C d ell h u r s H⁻¹ η A₂ D₂ hD₂
      ht.le ht1 hη.le hη1 hb
    rw [mul_comm H⁻¹ η, ← div_eq_mul_inv] at hs
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hs
  · intro g hg hg1 hCsm hstop hdiag hgap
    apply leastAugmentedSingularValue_ge
    intro h u hu
    rw [div_eq_mul_inv] at hCsm
    have hb := hsma _
      (smallMember B c₀ hB Q C d (H⁻¹ • ell) h u r s H⁻¹ g hQ hC hshape ht.le ht1
        hg.le hg1 he hu hCsm hstop hdiag hgap)
    have hs := specialized_estimate Q C d ell h u r s H⁻¹ g A₃ D₃ hD₃
      ht.le ht1 hg.le hg1 hb
    rw [mul_comm H⁻¹ g, ← div_eq_mul_inv] at hs
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hs

end PaperII.CubicThresholds
