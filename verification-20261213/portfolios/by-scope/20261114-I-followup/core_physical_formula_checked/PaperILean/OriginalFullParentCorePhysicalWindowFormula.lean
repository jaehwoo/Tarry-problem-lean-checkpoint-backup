import PaperILean.StoppedStatePolynomialFamily
import PaperILean.PolynomialSingularValueDefinability
import PaperILean.OrderedSingularComparison

/-! First-order formulas for the complete coefficient and physical windows
of a polynomial family of actual normalized frames. The three ordered
singular values and the universal translation direction are retained. -/

noncomputable section

namespace PaperI.FullParentCore

open FirstOrder Set
open scoped Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α : Type*} [Finite α]

private abbrev Poly (α : Type*) := MvPolynomial α ℝ

private theorem polynomial_norm_window_definable {ι : Type*} [Fintype ι]
    (p : ι → Poly α) (R : Poly α) :
    (univ : Set ℝ).Definable Language.ring
      {x : α → ℝ | coordinateL2Norm (fun i => MvPolynomial.eval x (p i)) ≤ MvPolynomial.eval x R} := by
  let q := ∑ i, (p i)^2
  convert (realPolynomial_nonneg_definable R).inter (realPolynomial_le_definable q (R^2)) using 1
  ext x
  simp only [mem_inter_iff,mem_setOf_eq,map_pow,q,MvPolynomial.eval_sum]
  constructor
  · intro h
    exact ⟨(coordinateL2Norm_nonneg _).trans h, by
      rw [← coordinateL2Norm_sq]
      exact (sq_le_sq₀ (coordinateL2Norm_nonneg _) ((coordinateL2Norm_nonneg _).trans h)).mpr h⟩
  · rintro ⟨hR,h⟩
    rw [← coordinateL2Norm_sq] at h
    exact (sq_le_sq₀ (coordinateL2Norm_nonneg _) hR).mp h

private theorem polynomial_matrix_HS_window_definable (A : Matrix (Fin 3) (Fin 3) (Poly α))
    (R : Poly α) :
    (univ : Set ℝ).Definable Language.ring
      {x : α → ℝ | matrixFullHSNorm (fun i j => MvPolynomial.eval x (A i j)) ≤ MvPolynomial.eval x R} := by
  convert polynomial_norm_window_definable (fun ij : Fin 3 × Fin 3 => A ij.1 ij.2) R using 1

private theorem polynomial_singularValue_window_definable
    (A : Matrix (Fin 3) (Fin 3) (Poly α)) (lb ub : Fin 3 → Poly α) :
    (univ : Set ℝ).Definable Language.ring
      {x : α → ℝ | ∀ i : Fin 3, MvPolynomial.eval x (lb i) ≤
        descendingSingularValues (fun r j => MvPolynomial.eval x (A r j)) i.rev ∧
        descendingSingularValues (fun r j => MvPolynomial.eval x (A r j)) i.rev ≤
          MvPolynomial.eval x (ub i)} := by
  apply realDefinable_finite_all
  intro i
  let V := fun r j => MvPolynomial.rename (Sum.inl : α → α ⊕ Unit) (A r j)
  let s : Poly (α ⊕ Unit) := MvPolynomial.X (Sum.inr ())
  have hg := polynomialSingularValueGraph_definable V s i.rev
  have hL := realPolynomial_le_definable (MvPolynomial.rename Sum.inl (lb i)) s
  have hU := realPolynomial_le_definable s (MvPolynomial.rename Sum.inl (ub i))
  convert realDefinable_exists (hg.inter (hL.inter hU)) using 1
  ext x
  simp only [mem_setOf_eq,mem_inter_iff,V,s,MvPolynomial.eval_X,
    MvPolynomial.eval_rename,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun _ => _,rfl,h⟩
  · rintro ⟨w,hw,hL,hU⟩
    exact ⟨hw ▸ hL,hw ▸ hU⟩

theorem frameAscendingSingularValues_source (B : PositiveFrame) (e : Fin 3 → ℝ) :
    (HasFrameSingularValues B e ∧ e 0 ≤ e 1 ∧ e 1 ≤ e 2) ↔
      ∀ i, e i = descendingSingularValues B.val i.rev := by
  have hr (i : Fin 3) : frameSingularValues B i = rectangularSingularValues B.val i := rfl
  constructor
  · rintro ⟨⟨σ,hσ⟩,h01,h12⟩
    have hmono : Monotone e := fun i j hij => orderedComparison_monotone e h01 h12 hij
    let π : Equiv.Perm (Fin 3) := Fin.revPerm.trans σ
    have hπ : rectangularSingularValues B.val ∘ π = e ∘ Fin.rev := by
      funext i
      simpa only [Function.comp_apply,π,Equiv.trans_apply,Fin.revPerm_apply,hr] using (hσ i.rev).symm
    have hanti : Antitone (rectangularSingularValues B.val ∘ π) := by
      rw [hπ]
      exact hmono.comp_antitone Fin.rev_anti
    have hEq := descendingSingularValues_unique B.val π hanti
    rw [hπ] at hEq
    intro i
    simpa [Function.comp_def] using congrFun hEq i.rev
  · intro h
    have hEq : e = fun i => descendingSingularValues B.val i.rev := funext h
    subst e
    exact ⟨⟨Fin.revPerm.trans (singularValueOrder B.val), fun i => (hr _).symm⟩,
      descendingSingularValues_antitone _ (by decide : (1 : Fin 3).rev ≤ (0 : Fin 3).rev),
      descendingSingularValues_antitone _ (by decide : (2 : Fin 3).rev ≤ (1 : Fin 3).rev)⟩

theorem polynomialAugmentedStop_definable {k : ℕ}
    (F : MonomialIndex k → Poly α) (q : Fin 3 → Poly α)
    (A : Matrix (Fin 3) (Fin 3) (Poly α)) (P : Poly α) :
    (univ : Set ℝ).Definable Language.ring {x : α → ℝ | 2 ≤ MvPolynomial.eval x P ∧
      AugmentedTranslationStopped (MvPolynomial.eval x P)
        (fun i => MvPolynomial.eval x (F i), fun i => MvPolynomial.eval x (q i),
          fun i j => MvPolynomial.eval x (A i j))} := by
  let S (x : α → ℝ) : AugmentedState k :=
    (fun i => MvPolynomial.eval x (F i), fun i => MvPolynomial.eval x (q i),
      fun i j => MvPolynomial.eval x (A i j))
  let ψ : StoppedStateVariable k → Poly α :=
    Sum.elim (fun _ => P) (Sum.elim F (Sum.elim q (fun ij => A ij.1 ij.2)))
  let η : StoppedStateVariable k ⊕ Fin 3 → Poly (α ⊕ Fin 3) :=
    Sum.elim (fun i => MvPolynomial.rename Sum.inl (ψ i)) (fun i => MvPolynomial.X (Sum.inr i))
  have hψ (x : α → ℝ) : (fun i => MvPolynomial.eval x (ψ i)) =
      stoppedStateCoordinates (MvPolynomial.eval x P) (S x) := by
    funext i
    rcases i with u | (e | (i | ij)) <;> rfl
  have hη (x : α → ℝ) (u : Fin 3 → ℝ) :
      (fun i => MvPolynomial.eval (Sum.elim x u) (η i)) =
        Sum.elim (stoppedStateCoordinates (MvPolynomial.eval x P) (S x)) u := by
    funext i
    rcases i with i | j
    · simpa [η,MvPolynomial.eval_rename,Function.comp_def] using congrFun (hψ x) i
    · simp [η]
  let I := MvPolynomial.bind₁ ψ (stoppedParameterPolynomial k)
  let W := MvPolynomial.bind₁ ψ (stoppedWindowPolynomial k)
  let T := MvPolynomial.bind₁ η (stoppedTranslationPolynomial k)
  have h := (realPolynomial_nonneg_definable I).inter ((realPolynomial_nonneg_definable W).inter
    (realDefinable_forall (realPolynomial_nonneg_definable T)))
  convert h using 1
  ext x
  change (2 ≤ MvPolynomial.eval x P ∧ AugmentedTranslationStopped (MvPolynomial.eval x P) (S x)) ↔ _
  unfold MvPolynomial.eval at hψ hη
  simp only [mem_setOf_eq,mem_inter_iff,I,W,T,MvPolynomial.eval,MvPolynomial.eval₂Hom_bind₁]
  simpa only [hψ,hη,MvPolynomial.eval] using
    stoppedFamily_iff_polynomial_conditions (MvPolynomial.eval x P) (S x)

/-- Full polynomial coefficient, physical norm, determinant, ordered RQ,
and augmented translation inequalities in common finite coordinates. -/
theorem polynomialFullParentWindows_definable {k : ℕ}
    (F F₀ : MonomialIndex k → Poly α) (q : Fin 3 → Poly α)
    (A : Matrix (Fin 3) (Fin 3) (Poly α)) (P defectRadius centerRadius matrixRadius anchorDet : Poly α)
    (lb ub : Fin 3 → Poly α) :
    (univ : Set ℝ).Definable Language.ring {x : α → ℝ |
      let G : CoefficientSpace k := fun i => MvPolynomial.eval x (F i)
      let G₀ : CoefficientSpace k := fun i => MvPolynomial.eval x (F₀ i)
      let y : PhysicalSpace := fun i => MvPolynomial.eval x (q i)
      let B : Matrix (Fin 3) (Fin 3) ℝ := fun i j => MvPolynomial.eval x (A i j)
      coefficientEuclideanNorm (G-G₀) ≤ MvPolynomial.eval x defectRadius ∧
      physicalEuclideanNorm y ≤ MvPolynomial.eval x centerRadius ∧
      matrixFullHSNorm B ≤ MvPolynomial.eval x matrixRadius ∧
      0 < B.det ∧ B.det = MvPolynomial.eval x anchorDet ∧
      (∀ i : Fin 3, MvPolynomial.eval x (lb i) ≤ descendingSingularValues B i.rev ∧
        descendingSingularValues B i.rev ≤ MvPolynomial.eval x (ub i)) ∧
      2 ≤ MvPolynomial.eval x P ∧ AugmentedTranslationStopped (MvPolynomial.eval x P) (G,y,B)} := by
  let D := A.det
  have hDf := polynomial_norm_window_definable (fun i => F i-F₀ i) defectRadius
  have hQ := polynomial_norm_window_definable q centerRadius
  have hM := polynomial_matrix_HS_window_definable A matrixRadius
  have hP := (realPolynomial_le_definable D 0).compl
  have hD := realPolynomial_zero_definable (D-anchorDet)
  have hB := polynomial_singularValue_window_definable A lb ub
  have hS := polynomialAugmentedStop_definable F q A P
  convert hDf.inter (hQ.inter (hM.inter (hP.inter (hD.inter (hB.inter hS))))) using 1
  ext x
  have hDet : MvPolynomial.eval x D = (Matrix.of fun i j => MvPolynomial.eval x (A i j)).det := by
    rw [show D = A.det from rfl, RingHom.map_det]
    rfl
  simp only [mem_setOf_eq,mem_inter_iff,mem_compl_iff,not_le,map_sub,map_zero,sub_eq_zero,hDet,Pi.sub_apply]
  rfl

end PaperI.FullParentCore
