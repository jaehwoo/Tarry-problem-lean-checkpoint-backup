import PaperILean.OriginalFullParentCorePhysicalWindowFormula

/-! The exact second outer stop at a separately prescribed numerical scale. -/

noncomputable section

namespace PaperI.FullParentCore
open FirstOrder Set Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem polynomialQuantitativeStop_definable {α : Type*} [Finite α] {k : ℕ}
    (F : MonomialIndex k → MvPolynomial α ℝ) (q : Fin 3 → MvPolynomial α ℝ)
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial α ℝ)) (s : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {x : α → ℝ |
      ∀ u : PhysicalSpace,
        (MvPolynomial.eval x s)^2 * physicalEuclideanNorm u^2 ≤
        coefficientEuclideanNorm (directionalCoefficientMap k u (fun i => MvPolynomial.eval x (F i)))^2 +
        physicalEuclideanNorm ((Matrix.of fun i j => MvPolynomial.eval x (A i j)) *ᵥ u)^2} := by
  let S (x : α → ℝ) : AugmentedState k :=
    (fun i => MvPolynomial.eval x (F i), fun i => MvPolynomial.eval x (q i),
      fun i j => MvPolynomial.eval x (A i j))
  let ψ : StoppedStateVariable k → MvPolynomial α ℝ :=
    Sum.elim (fun _ => 0) (Sum.elim F (Sum.elim q (fun ij => A ij.1 ij.2)))
  let η : StoppedStateVariable k ⊕ Fin 3 → MvPolynomial (α ⊕ Fin 3) ℝ :=
    Sum.elim (fun i => MvPolynomial.rename Sum.inl (ψ i)) (fun i => MvPolynomial.X (Sum.inr i))
  have hψ (x : α → ℝ) : (fun i => MvPolynomial.eval x (ψ i)) = stoppedStateCoordinates 0 (S x) := by
    funext i
    rcases i with u | (e | (i | ij))
    · simp [ψ,stoppedStateCoordinates]
    · rfl
    · rfl
    · rfl
  have hη (x : α → ℝ) (u : Fin 3 → ℝ) :
      (fun i => MvPolynomial.eval (Sum.elim x u) (η i)) = Sum.elim (stoppedStateCoordinates 0 (S x)) u := by
    funext i
    rcases i with i | j
    · simpa [η,MvPolynomial.eval_rename,Function.comp_def] using congrFun (hψ x) i
    · simp [η]
  let W : MvPolynomial (α ⊕ Fin 3) ℝ :=
    (∑ r : AugmentedCoordinateIndex k, (MvPolynomial.bind₁ η (translationImagePolynomial k r))^2) -
      (MvPolynomial.rename Sum.inl s)^2 * (∑ i : Fin 3, (MvPolynomial.X (Sum.inr i))^2)
  have h := realDefinable_forall (realPolynomial_nonneg_definable W)
  convert h using 1
  ext x
  simp only [mem_setOf_eq]
  apply forall_congr'
  intro u
  have hR (r : AugmentedCoordinateIndex k) :
      MvPolynomial.eval (Sum.elim x u) (MvPolynomial.bind₁ η (translationImagePolynomial k r)) =
      (augmentedOrbitMatrix k (S x) *ᵥ upperAffineTranslationCoordinates u) r := by
    change MvPolynomial.eval₂Hom (RingHom.id ℝ) (Sum.elim x u)
      (MvPolynomial.bind₁ η (translationImagePolynomial k r)) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval (fun i => MvPolynomial.eval (Sum.elim x u) (η i))
      (translationImagePolynomial k r) = _
    rw [hη]
    exact eval_translationImagePolynomial 0 (S x) u r
  rw [show MvPolynomial.eval (Sum.elim x u) W =
      (∑ r : AugmentedCoordinateIndex k, ((augmentedOrbitMatrix k (S x) *ᵥ
        upperAffineTranslationCoordinates u) r)^2) -
      (MvPolynomial.eval x s)^2 * (∑ i : Fin 3, (u i)^2) by
    simp [W,hR,MvPolynomial.eval_sum,MvPolynomial.eval_rename,Function.comp_def] ]
  rw [sub_nonneg,← coordinateL2Norm_sq,← coordinateL2Norm_sq]
  rw [augmentedOrbitMatrix_norm,augmentedOrbit_translation_norm_sq]
  rfl

end PaperI.FullParentCore
