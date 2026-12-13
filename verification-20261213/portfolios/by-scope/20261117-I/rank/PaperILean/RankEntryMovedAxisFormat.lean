import PaperILean.RankEntryComparatorFormat

/-! The moved-axis witness used by the rank-entry approximation, with both
complete states, both actual roots and their original coefficient windows. -/

noncomputable section
namespace PaperI.RankEntrySelection

open Set FirstOrder FullParentCore
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α : Type} [Finite α]

theorem actualAxisRootTest_definable {k : ℕ} (n : ℕ) (η : ℝ)
    (F : MonomialIndex k → MvPolynomial α ℝ) (u : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {z : α → ℝ |
      onAxis (actualAxisRootRelation k n η) (fun i => MvPolynomial.eval z (F i)) (MvPolynomial.eval z u)} := by
  let G : MonomialIndex k ⊕ Unit → MvPolynomial α ℝ := Sum.elim F (fun _ => u)
  have h := polynomialMap_preimage_definable G (actualAxisRootRelation_definable k n η)
  exact h

theorem actualAxisDisplacement_definable {k : ℕ} (A : ℝ) (hA : 0 ≤ A)
    (F G : MonomialIndex k → MvPolynomial α ℝ) (u v : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {z : α → ℝ |
      let e := MvPolynomial.eval z
      |e v-e u| ≤ A*coefficientEuclideanNorm (fun i => e (F i)-e (G i))} := by
  let p : MvPolynomial α ℝ := (v-u)^2
  let q : MvPolynomial α ℝ := MvPolynomial.C (A^2) *
    ∑ i, (F i-G i)^2
  convert realPolynomial_le_definable p q using 1
  ext z
  let e := MvPolynomial.eval z
  let d := fun i => e (F i)-e (G i)
  change |e v-e u| ≤ A * coefficientEuclideanNorm d ↔ e p ≤ e q
  have h : 0 ≤ A * coefficientEuclideanNorm d := mul_nonneg hA (coefficientEuclideanNorm_nonneg _)
  rw [← sq_le_sq₀ (abs_nonneg _) h, sq_abs, mul_pow]
  have hn : coefficientEuclideanNorm d ^ 2 = ∑ i, (e (F i)-e (G i))^2 := by
    unfold coefficientEuclideanNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [e, p, q, map_pow, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_sum, hn]

abbrev MovedAxisWitnessIndex (k : ℕ) := AugmentedCoordinateIndex k ⊕ Fin 2

def movedAxisWindowRelation (k m : ℕ) (P Q ε : ℝ) :
    Set ((AugmentedCoordinateIndex k ⊕ MovedAxisWitnessIndex k) → ℝ) :=
  {z | let S := (augmentedStateCoordinates k).symm (z ∘ Sum.inl)
       let T := (augmentedStateCoordinates k).symm (z ∘ Sum.inr ∘ Sum.inl)
       let u := z (Sum.inr (Sum.inr 0))
       let v := z (Sum.inr (Sum.inr 1))
       AugmentedTranslationStopped P S ∧ AugmentedTranslationStopped (2*P) T ∧
       (augmentedOrbitMatrix k T).rank = 4 ∧ augmentedStateNorm (S-T) < ε ∧
       2 ≤ m ∧ m ≤ k/2 ∧ |u|+1 ≤ Q ∧ |v| ≤ Q ∧
       |v-u| ≤ (2*Q^2)*coefficientEuclideanNorm (S.1-T.1) ∧
       onAxis (actualAxisRootRelation k (m-1) (1/Q)) T.1 u ∧
       onAxis (actualAxisRootRelation k (m-1) (1/(2*Q))) S.1 v}

theorem movedAxisWindowRelation_definable (k m : ℕ) {P Q ε : ℝ}
    (hP : 2 ≤ P) (hε : 0 < ε) :
    (univ : Set ℝ).Definable Language.ring (movedAxisWindowRelation k m P Q ε) := by
  let V := AugmentedCoordinateIndex k ⊕ MovedAxisWitnessIndex k
  let S : AugmentedCoordinateIndex k → MvPolynomial V ℝ := fun i => MvPolynomial.X (Sum.inl i)
  let T : AugmentedCoordinateIndex k → MvPolynomial V ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inl i))
  let F : MonomialIndex k → MvPolynomial V ℝ := S ∘ Sum.inl
  let G : MonomialIndex k → MvPolynomial V ℝ := T ∘ Sum.inl
  let u : MvPolynomial V ℝ := MvPolynomial.X (Sum.inr (Sum.inr 0))
  let v : MvPolynomial V ℝ := MvPolynomial.X (Sum.inr (Sum.inr 1))
  have hn := actualAugmentedComparison_definable hP hε S T
  have hu := polynomialAbs_le_definable u (MvPolynomial.C (Q-1))
  have hv := polynomialAbs_le_definable v (MvPolynomial.C Q)
  have hd := actualAxisDisplacement_definable (2*Q^2) (by positivity) F G u v
  have hg := actualAxisRootTest_definable (m-1) (1/Q) G u
  have hf := actualAxisRootTest_definable (m-1) (1/(2*Q)) F v
  by_cases hm : 2 ≤ m ∧ m ≤ k/2
  · convert hn.inter (hu.inter (hv.inter (hd.inter (hg.inter hf)))) using 1
    ext z
    let S0 := (augmentedStateCoordinates k).symm (z ∘ Sum.inl)
    let T0 := (augmentedStateCoordinates k).symm (z ∘ Sum.inr ∘ Sum.inl)
    let u0 := z (Sum.inr (Sum.inr 0))
    let v0 := z (Sum.inr (Sum.inr 1))
    let C := AugmentedTranslationStopped P S0 ∧ AugmentedTranslationStopped (2*P) T0 ∧
      (augmentedOrbitMatrix k T0).rank=4 ∧ augmentedStateNorm (S0-T0)<ε
    let D := |v0-u0| ≤ (2*Q^2)*coefficientEuclideanNorm (S0.1-T0.1)
    let U := onAxis (actualAxisRootRelation k (m-1) (1/Q)) T0.1 u0
    let V := onAxis (actualAxisRootRelation k (m-1) (1/(2*Q))) S0.1 v0
    have hU : |u0|+1 ≤ Q ↔ |u0| ≤ Q-1 := by constructor <;> intro h <;> linarith
    have h1 : MvPolynomial.eval z u=u0 := by simp [u,u0]
    have h2 : MvPolynomial.eval z v=v0 := by simp [v,v0]
    have hS : (fun i => MvPolynomial.eval z (S i)) = z ∘ Sum.inl := by
      funext i
      simp [S]
    have hT : (fun i => MvPolynomial.eval z (T i)) = z ∘ Sum.inr ∘ Sum.inl := by
      funext i
      simp [T]
    have hF : (fun i => MvPolynomial.eval z (F i))=S0.1 := by
      funext i
      simp [F,S,S0,augmentedStateCoordinates]
    have hG : (fun i => MvPolynomial.eval z (G i))=T0.1 := by
      funext i
      simp [G,T,T0,augmentedStateCoordinates]
    have hd' : (fun i => MvPolynomial.eval z (F i)-MvPolynomial.eval z (G i))=S0.1-T0.1 :=
      congrArg₂ (· - ·) hF hG
    simp only [movedAxisWindowRelation, Set.mem_inter_iff]
    change
      (AugmentedTranslationStopped P S0 ∧ AugmentedTranslationStopped (2*P) T0 ∧
       (augmentedOrbitMatrix k T0).rank = 4 ∧ augmentedStateNorm (S0-T0) < ε ∧
       2 ≤ m ∧ m ≤ k/2 ∧ |u0|+1 ≤ Q ∧ |v0| ≤ Q ∧ D ∧ U ∧ V) ↔
      (let X := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval z (S i))
       let Y := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval z (T i))
       AugmentedTranslationStopped P X ∧ AugmentedTranslationStopped (2*P) Y ∧
          (augmentedOrbitMatrix k Y).rank = 4 ∧ augmentedStateNorm (X-Y) < ε) ∧
      |MvPolynomial.eval z u| ≤ MvPolynomial.eval z (MvPolynomial.C (Q-1)) ∧
      |MvPolynomial.eval z v| ≤ MvPolynomial.eval z (MvPolynomial.C Q) ∧
      |MvPolynomial.eval z v-MvPolynomial.eval z u| ≤ (2*Q^2)*coefficientEuclideanNorm
        (fun i => MvPolynomial.eval z (F i)-MvPolynomial.eval z (G i)) ∧
      onAxis (actualAxisRootRelation k (m-1) (1/Q)) (fun i => MvPolynomial.eval z (G i)) (MvPolynomial.eval z u) ∧
      onAxis (actualAxisRootRelation k (m-1) (1/(2*Q))) (fun i => MvPolynomial.eval z (F i)) (MvPolynomial.eval z v)
    simp only [hS,hT,h1,h2,hd',hF,hG,hU, MvPolynomial.eval_C]
    change
      (AugmentedTranslationStopped P S0 ∧ AugmentedTranslationStopped (2*P) T0 ∧
       (augmentedOrbitMatrix k T0).rank = 4 ∧ augmentedStateNorm (S0-T0) < ε ∧
       2 ≤ m ∧ m ≤ k/2 ∧ |u0| ≤ Q-1 ∧ |v0| ≤ Q ∧ D ∧ U ∧ V) ↔
      C ∧ |u0| ≤ Q-1 ∧ |v0| ≤ Q ∧ D ∧ U ∧ V
    dsimp only [C]
    tauto
  · convert (definable_empty : (univ : Set ℝ).Definable Language.ring (∅ : Set (V → ℝ))) using 1
    ext z
    simp only [movedAxisWindowRelation, mem_setOf_eq, mem_empty_iff_false]
    constructor
    · intro h
      exact hm ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩
    · exact False.elim

end PaperI.RankEntrySelection
