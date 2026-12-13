import PaperILean.OriginalGaussFullWindows
import PaperILean.StoppedOrbitFirstOrderGraphs

/-! The original augmented windows and physical stop are finite-coordinate
real formulas. The universal translation direction is retained. -/
noncomputable section
open scoped Matrix BigOperators
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussStopVariable (k : ℕ) := Unit ⊕ AugmentedCoordinateIndex k

def originalGaussStopWindow {k : ℕ} (s : OriginalGaussStopVariable k → ℝ) : Prop :=
  ∀ u : PhysicalSpace, (s (.inl ()))^2 * physicalEuclideanNorm u^2 ≤
    augmentedStateNorm (augmentedOrbitDifferential k
      ((augmentedStateCoordinates k).symm (s ∘ Sum.inr))
      (upperAffineTranslationCoordinates u))^2

theorem originalGaussStopWindow_exact {k : ℕ}
    (s : ℝ) (F : CoefficientSpace k) (q : PhysicalSpace) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    originalGaussStopWindow (Sum.elim (fun _ => s) (augmentedStateCoordinates k (F,(q,M)))) ↔
      ∀ u : PhysicalSpace, s^2 * physicalEuclideanNorm u^2 ≤
        coefficientEuclideanNorm (directionalCoefficientMap k u F)^2 +
          physicalEuclideanNorm (M *ᵥ u)^2 := by
  simp only [originalGaussStopWindow,Sum.elim_inl,Sum.elim_comp_inr,LinearEquiv.symm_apply_apply,
    augmentedOrbit_translation_norm_sq]

private theorem gaussPhysical_quotient_term {k : ℕ}
    (z : OriginalGaussStopVariable k → ℝ) (u : PhysicalSpace) :
    augmentedStateNorm (augmentedOrbitDifferential k
      ((augmentedStateCoordinates k).symm (z ∘ Sum.inr)) (upperAffineTranslationCoordinates u))^2 =
      ∑ i, ((augmentedOrbitMatrix k ((augmentedStateCoordinates k).symm (z ∘ Sum.inr)) *ᵥ
        upperAffineTranslationCoordinates u) i)^2 := by
  rw [← coordinateL2Norm_sq,augmentedOrbitMatrix_norm]

theorem originalGaussStopWindow_definable (k : ℕ) :
    (univ : Set ℝ).Definable Language.ring {x : OriginalGaussStopVariable k → ℝ | originalGaussStopWindow x} := by
  let A := OriginalGaussStopVariable k
  let V := A ⊕ Fin 3
  let coord : AugmentedCoordinateIndex k → V := Sum.inl ∘ Sum.inr
  let B (i : AugmentedCoordinateIndex k) (j : Fin 6) :=
    MvPolynomial.rename coord (augmentedOrbitEntryPolynomial k i j)
  let e (i : Fin 3) : MvPolynomial V ℝ := MvPolynomial.X (Sum.inr i)
  let v : Fin 6 → MvPolynomial V ℝ := ![0,0,e 0,0,e 1,e 2]
  let U : MvPolynomial V ℝ := (MvPolynomial.X (.inl (.inl ())))^2 * ∑ j, (e j)^2
  let T : MvPolynomial V ℝ := ∑ i, (∑ j, B i j*v j)^2
  have hx (z : A → ℝ) (u : PhysicalSpace) :
      MvPolynomial.eval (Sum.elim z u) U = (z (.inl ()))^2 * physicalEuclideanNorm u^2 := by
    simp [U,e,map_sum,physicalEuclideanNorm,coordinateL2Norm_sq]
  have hy (z : A → ℝ) (u : PhysicalSpace) :
      MvPolynomial.eval (Sum.elim z u) T =
        augmentedStateNorm (augmentedOrbitDifferential k
          ((augmentedStateCoordinates k).symm (z ∘ Sum.inr)) (upperAffineTranslationCoordinates u))^2 := by
    rw [gaussPhysical_quotient_term]
    have hB (i : AugmentedCoordinateIndex k) (j : Fin 6) :
        MvPolynomial.eval (Sum.elim z u) (B i j) =
          augmentedOrbitMatrix k ((augmentedStateCoordinates k).symm (z ∘ Sum.inr)) i j := by
      dsimp only [B]
      rw [MvPolynomial.eval_rename,eval_augmentedOrbitEntryPolynomial_coordinates]
      rfl
    have hV (j : Fin 6) : MvPolynomial.eval (Sum.elim z u) (v j) = upperAffineTranslationCoordinates u j := by
      fin_cases j <;> simp [v,e,upperAffineTranslationCoordinates]
    simp only [T,map_sum,map_pow,map_mul,hB,hV,Matrix.mulVec,dotProduct]
  convert realDefinable_forall (realPolynomial_le_definable U T) using 1
  ext z
  change originalGaussStopWindow z ↔
    ∀ u : PhysicalSpace, MvPolynomial.eval (Sum.elim z u) U ≤ MvPolynomial.eval (Sum.elim z u) T
  apply forall_congr'
  intro u
  rw [hx,hy]

abbrev OriginalGaussUpperWindowsVariable (k : ℕ) :=
  AugmentedCoordinateIndex k ⊕ (MonomialIndex k ⊕ Fin 4)

def originalGaussUpperWindowsCoordinates {k : ℕ} (S : AugmentedState k)
    (Model : CoefficientSpace k) (H defect position matrix : ℝ) : OriginalGaussUpperWindowsVariable k → ℝ :=
  Sum.elim (augmentedStateCoordinates k S) (Sum.elim Model ![H,defect,position,matrix])

def originalGaussUpperWindows {k : ℕ} (strict : Bool) (x : OriginalGaussUpperWindowsVariable k → ℝ) : Prop :=
  let S := (augmentedStateCoordinates k).symm (x ∘ Sum.inl)
  let V := x ∘ Sum.inr ∘ Sum.inl
  let h := x ∘ Sum.inr ∘ Sum.inr
  let le := if strict then (· < ·) else (· ≤ ·)
  le (augmentedStateNorm S) (h 0) ∧ le (coefficientEuclideanNorm (S.1-V)) (h 1) ∧
    le (physicalEuclideanNorm S.2.1) (h 2) ∧ le (matrixFullHSNorm S.2.2) (h 3)

private theorem nonnegative_norm_le_iff {u v : ℝ} (hu : 0 ≤ u) : u ≤ v ↔ 0 ≤ v ∧ u^2 ≤ v^2 := by
  refine ⟨fun huv => ⟨hu.trans huv,(sq_le_sq₀ hu (hu.trans huv)).mpr huv⟩,?_⟩
  rintro ⟨hv,h⟩
  exact (sq_le_sq₀ hu hv).mp h

private theorem nonnegative_norm_lt_iff {u v : ℝ} (hu : 0 ≤ u) : u < v ↔ 0 < v ∧ u^2 < v^2 := by
  refine ⟨fun huv => ⟨hu.trans_lt huv,(sq_lt_sq₀ hu (hu.trans_lt huv).le).mpr huv⟩,?_⟩
  rintro ⟨hv,h⟩
  exact (sq_lt_sq₀ hu hv.le).mp h

theorem originalGaussUpperWindows_definable (k : ℕ) (strict : Bool) :
    (univ : Set ℝ).Definable Language.ring
      {x : OriginalGaussUpperWindowsVariable k → ℝ | originalGaussUpperWindows strict x} := by
  let V := OriginalGaussUpperWindowsVariable k
  let bound (i : Fin 4) : MvPolynomial V ℝ := MvPolynomial.X (.inr (.inr i))
  let A (p : AugmentedCoordinateIndex k) : MvPolynomial V ℝ := MvPolynomial.X (.inl p)
  let U : MvPolynomial V ℝ := ∑ p, (A p)^2
  let D : MvPolynomial V ℝ := ∑ j : MonomialIndex k, (A (.inl j) - MvPolynomial.X (.inr (.inl j)))^2
  let P : MvPolynomial V ℝ := ∑ j : Fin 3, (A (.inr (.inl j)))^2
  let M : MvPolynomial V ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (A (.inr (.inr (i,j))))^2
  have hU (x : V → ℝ) : MvPolynomial.eval x U =
      augmentedStateNorm ((augmentedStateCoordinates k).symm (x ∘ Sum.inl))^2 := by
    simp only [U,A,map_sum,map_pow,MvPolynomial.eval_X,augmentedStateNorm,coordinateL2Norm_sq,
      LinearEquiv.apply_symm_apply,Function.comp_def]
  have hD (x : V → ℝ) : MvPolynomial.eval x D =
      coefficientEuclideanNorm (((augmentedStateCoordinates k).symm (x ∘ Sum.inl)).1 -
        (x ∘ Sum.inr ∘ Sum.inl))^2 := by
    simp only [D,A,map_sum,map_pow,map_sub,MvPolynomial.eval_X,coefficientEuclideanNorm,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rfl
  have hP (x : V → ℝ) : MvPolynomial.eval x P =
      physicalEuclideanNorm ((augmentedStateCoordinates k).symm (x ∘ Sum.inl)).2.1^2 := by
    simp only [P,A,map_sum,map_pow,MvPolynomial.eval_X,physicalEuclideanNorm,coordinateL2Norm_sq]
    rfl
  have hM (x : V → ℝ) : MvPolynomial.eval x M =
      matrixFullHSNorm ((augmentedStateCoordinates k).symm (x ∘ Sum.inl)).2.2^2 := by
    simp only [M,A,map_sum,map_pow,MvPolynomial.eval_X,matrixFullHSNorm_sq]
    rfl
  cases strict
  · let test (q : MvPolynomial V ℝ) (i : Fin 4) :=
      (realPolynomial_nonneg_definable (bound i)).inter (realPolynomial_le_definable q ((bound i)^2))
    convert (test U 0).inter ((test D 1).inter ((test P 2).inter (test M 3))) using 1
    ext x
    simp only [originalGaussUpperWindows, Bool.false_eq_true, if_false,mem_setOf_eq,
      mem_inter_iff,hU,hD,hP,hM,bound,map_pow,MvPolynomial.eval_X, Function.comp_def]
    rw [nonnegative_norm_le_iff (augmentedStateNorm_nonneg _),
      nonnegative_norm_le_iff (coefficientEuclideanNorm_nonneg _),
      nonnegative_norm_le_iff (physicalEuclideanNorm_nonneg _),
      nonnegative_norm_le_iff (matrixFullHSNorm_nonneg _)]
    rfl
  · let test (q : MvPolynomial V ℝ) (i : Fin 4) :=
      (realPolynomial_le_definable (bound i) 0).compl.inter
        (realPolynomial_le_definable ((bound i)^2) q).compl
    convert (test U 0).inter ((test D 1).inter ((test P 2).inter (test M 3))) using 1
    ext x
    simp only [originalGaussUpperWindows, if_true,mem_setOf_eq,mem_inter_iff,mem_compl_iff,
      not_le,map_zero, hU,hD,hP,hM,bound,map_pow,MvPolynomial.eval_X, Function.comp_def]
    rw [nonnegative_norm_lt_iff (augmentedStateNorm_nonneg _),
      nonnegative_norm_lt_iff (coefficientEuclideanNorm_nonneg _),
      nonnegative_norm_lt_iff (physicalEuclideanNorm_nonneg _),
      nonnegative_norm_lt_iff (matrixFullHSNorm_nonneg _)]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,h₇,h₈⟩
      exact ⟨⟨not_le.mpr h₁,not_le.mpr h₂⟩,⟨not_le.mpr h₃,not_le.mpr h₄⟩,
        ⟨not_le.mpr h₅,not_le.mpr h₆⟩,not_le.mpr h₇,not_le.mpr h₈⟩
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,h₇,h₈⟩
      exact ⟨⟨not_le.mp h₁,not_le.mp h₂⟩,⟨not_le.mp h₃,not_le.mp h₄⟩,
        ⟨not_le.mp h₅,not_le.mp h₆⟩,not_le.mp h₇,not_le.mp h₈⟩

end PaperI
