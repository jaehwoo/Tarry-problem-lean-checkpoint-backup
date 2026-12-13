import PaperILean.GaussAtlasModelMatrix
import PaperILean.AffinePullback

/-! Transport of the entire parent coefficient space between the physical
axes and the fixed reference graph directions. Normal orders commute with
this transport because it leaves x unchanged. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (TriPoly)
open IteratedNormalFiltrationBasis (FullSpace fullCoefficientEquiv fullPolynomial)

private def axis (i : Fin 2) : Tangent := Pi.single i 1

def pointInReference (G : Tangent →L[ℝ] Tangent) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, G ![x 1,x 2] 0, G ![x 1,x 2] 1]

private def referenceCoordinates (G : Tangent →L[ℝ] Tangent) : Fin 3 → TriPoly :=
  ![X 0,
    C (G (axis 0) 0) * X 1 + C (G (axis 1) 0) * X 2,
    C (G (axis 0) 1) * X 1 + C (G (axis 1) 1) * X 2]

private theorem vector_axes (v : Tangent) : v = v 0 • axis 0 + v 1 • axis 1 := by
  ext i
  fin_cases i <;> simp [axis]

private theorem referenceCoordinates_eval (G : Tangent →L[ℝ] Tangent)
    (x : Fin 3 → ℝ) (i : Fin 3) : eval x (referenceCoordinates G i) = pointInReference G x i := by
  have h (j : Fin 2) : G ![x 1,x 2] j = x 1 * G (axis 0) j + x 2 * G (axis 1) j := by
    conv_lhs => rw [vector_axes (![x 1,x 2] : Tangent)]
    simp [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · simp [referenceCoordinates,pointInReference]
  · simp [referenceCoordinates,pointInReference,h,mul_comm]
  · simp [referenceCoordinates,pointInReference,h,mul_comm]

private theorem referenceCoordinates_degree (G : Tangent →L[ℝ] Tangent) (i : Fin 3) :
    (referenceCoordinates G i).totalDegree ≤ 1 := by
  have h (i : Fin 2) : (C (G (axis 0) i) * X (1 : Fin 3) + C (G (axis 1) i) * X 2 : TriPoly).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    exact max_le (by simpa using totalDegree_mul (C (G (axis 0) i)) (X (1 : Fin 3)))
      (by simpa using totalDegree_mul (C (G (axis 1) i)) (X (2 : Fin 3)))
  fin_cases i
  · simp [referenceCoordinates]
  · exact h 0
  · exact h 1

def referencePolynomial (G : Tangent →L[ℝ] Tangent) : TriPoly →ₐ[ℝ] TriPoly :=
  aeval (referenceCoordinates G)

theorem referencePolynomial_eval (G : Tangent →L[ℝ] Tangent) (P : TriPoly) (x : Fin 3 → ℝ) :
    eval x (referencePolynomial G P) = eval (pointInReference G x) P := by
  change aeval x (aeval (referenceCoordinates G) P) = _
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => aeval x (referenceCoordinates G i)) = pointInReference G x :=
    funext (referenceCoordinates_eval G x)
  rw [h]
  rfl

private theorem referenceCoordinates_pderiv (G : Tangent →L[ℝ] Tangent) (i : Fin 3) :
    pderiv 0 (referenceCoordinates G i) = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [referenceCoordinates,pderiv_X,pderiv_mul]

private theorem referencePolynomial_pderiv (G : Tangent →L[ℝ] Tangent) (P : TriPoly) :
    pderiv 0 (referencePolynomial G P) = referencePolynomial G (pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [referencePolynomial]
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P j hP =>
    simp only [referencePolynomial,map_mul] at hP ⊢
    rw [pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,hP,aeval_X,referenceCoordinates_pderiv,pderiv_X]
    fin_cases j <;> simp

theorem referencePolynomial_normal (G : Tangent →L[ℝ] Tangent) (r : ℕ) (P : TriPoly) :
    NormalFiltrationAction.normalDerivative r (referencePolynomial G P) =
      referencePolynomial G (NormalFiltrationAction.normalDerivative r P) := by
  induction r generalizing P with
  | zero => rfl
  | succ r hr =>
    rw [NormalFiltrationAction.normalDerivative_succ,NormalFiltrationAction.normalDerivative_succ,
      referencePolynomial_pderiv,hr]

private def referenceFullSpace (k : ℕ) (G : Tangent →L[ℝ] Tangent) : FullSpace k →ₗ[ℝ] FullSpace k where
  toFun P := ⟨referencePolynomial G P.val,
    (mem_restrictTotalDegree (Fin 3) k _).mpr ((linearSubstitution_degree _
      (referenceCoordinates_degree G) P.val).trans
        ((mem_restrictTotalDegree (Fin 3) k P.val).mp P.property))⟩
  map_add' P Q := Subtype.ext ((referencePolynomial G).map_add P.val Q.val)
  map_smul' a P := Subtype.ext (map_smul (referencePolynomial G) a P.val)

private def referenceFullMap (k : ℕ) (G : Tangent →L[ℝ] Tangent) :
    FullCoefficients k →ₗ[ℝ] FullCoefficients k :=
  (fullCoefficientEquiv k).toLinearMap.comp
    ((referenceFullSpace k G).comp (fullCoefficientEquiv k).symm.toLinearMap)

theorem fullPolynomial_referenceFullMap (k : ℕ) (G : Tangent →L[ℝ] Tangent) (R : FullCoefficients k) :
    (fullPolynomial k (referenceFullMap k G R)).val = referencePolynomial G (fullPolynomial k R).val := by
  have h := (fullCoefficientEquiv k).symm_apply_apply ((referenceFullSpace k G) (fullPolynomial k R))
  exact congrArg Subtype.val h

private theorem referenceFullMap_inverse (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) (R : FullCoefficients k) :
    referenceFullMap k (G.symm : Tangent →L[ℝ] Tangent) (referenceFullMap k (G : Tangent →L[ℝ] Tangent) R) = R := by
  apply (fullCoefficientEquiv k).symm.injective
  apply Subtype.ext
  change (fullPolynomial k _).val = (fullPolynomial k R).val
  rw [fullPolynomial_referenceFullMap,fullPolynomial_referenceFullMap]
  apply MvPolynomial.funext
  intro x
  rw [referencePolynomial_eval,referencePolynomial_eval]
  have hpair : (![pointInReference (G.symm : Tangent →L[ℝ] Tangent) x 1,
    pointInReference (G.symm : Tangent →L[ℝ] Tangent) x 2] : Tangent) = G.symm ![x 1,x 2] := by
    ext i
    fin_cases i <;> rfl
  have hx : pointInReference (G : Tangent →L[ℝ] Tangent)
      (pointInReference (G.symm : Tangent →L[ℝ] Tangent) x) = x := by
    ext i
    fin_cases i
    · rfl
    · change G (![pointInReference (G.symm : Tangent →L[ℝ] Tangent) x 1,
        pointInReference (G.symm : Tangent →L[ℝ] Tangent) x 2] : Tangent) 0 = x 1
      rw [hpair,G.apply_symm_apply]
      rfl
    · change G (![pointInReference (G.symm : Tangent →L[ℝ] Tangent) x 1,
        pointInReference (G.symm : Tangent →L[ℝ] Tangent) x 2] : Tangent) 1 = x 2
      rw [hpair,G.apply_symm_apply]
      rfl
  rw [hx]

def referenceFullEquiv (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) :
    FullCoefficients k ≃ₗ[ℝ] FullCoefficients k :=
  { referenceFullMap k (G : Tangent →L[ℝ] Tangent) with
    invFun := referenceFullMap k (G.symm : Tangent →L[ℝ] Tangent)
    left_inv := referenceFullMap_inverse k G
    right_inv := referenceFullMap_inverse k G.symm }

theorem referenceFullEquiv_normal (k r : ℕ) (G : Tangent ≃L[ℝ] Tangent)
    (R : FullCoefficients k) (x : Fin 3 → ℝ) :
    normalValue k (referenceFullEquiv k G R) r x =
      normalValue k R r (pointInReference (G : Tangent →L[ℝ] Tangent) x) := by
  change eval x (NormalFiltrationAction.normalDerivative r
    (fullPolynomial k (referenceFullMap k (G : Tangent →L[ℝ] Tangent) R)).val) = _
  rw [fullPolynomial_referenceFullMap,referencePolynomial_normal,referencePolynomial_eval]
  rfl

end PaperI.GaussAtlas
