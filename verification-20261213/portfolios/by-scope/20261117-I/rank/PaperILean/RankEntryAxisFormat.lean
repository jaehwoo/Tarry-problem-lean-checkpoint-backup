import PaperILean.RankEntryRootLabels
import PaperILean.OriginalProfileNormalAxis
import PaperILean.OriginalFullParentCoreOuterFormula

/-! The actual coefficient polynomial on the x-axis and its conditioned
normalization coordinates, with their literal joint real formulas. -/

noncomputable section
namespace PaperI.RankEntrySelection

open Set FirstOrder FullParentCore
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def actualAxisPolynomial {k : ℕ} (F : CoefficientSpace k) (n : ℕ) : Polynomial ℝ :=
  Polynomial.derivative^[n] (originalPureXPolynomial F)

private theorem actualAxisPolynomial_succ {k : ℕ} (F : CoefficientSpace k) (n : ℕ) :
    actualAxisPolynomial F (n+1) = (actualAxisPolynomial F n).derivative :=
  Function.iterate_succ_apply' Polynomial.derivative n _

theorem actualAxisPolynomial_eval {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u : ℝ) :
    (actualAxisPolynomial F n).eval u = originalNormalPhase F n ![u,0,0] := by
  induction n generalizing u with
  | zero =>
    rw [actualAxisPolynomial, originalNormalPhase_axis_iteratedDeriv, iteratedDeriv_zero]
    exact originalPureXPolynomial_eval F u
  | succ n ih =>
    rw [actualAxisPolynomial_succ]
    have h := (actualAxisPolynomial F n).hasDerivAt u
    have h' := originalNormalPhase_axis_hasDerivAt F n u 0 0
    rw [← h.deriv, ← h'.deriv]
    congr 1
    exact funext ih

theorem actualAxisPolynomial_degree {k : ℕ} (F : CoefficientSpace k) (n : ℕ) :
    (actualAxisPolynomial F n).natDegree ≤ k-n := by
  induction n with
  | zero => simpa only [actualAxisPolynomial, Function.iterate_zero, id_eq, Nat.sub_zero]
      using originalPureXPolynomial_natDegree_le F
  | succ n ih =>
    rw [actualAxisPolynomial_succ]
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)

theorem actualAxisPolynomial_nonzero_of_pivot {k : ℕ} {F : CoefficientSpace k} {n : ℕ} {u : ℝ}
    (hp : originalNormalPhase F (n+1) ![u,0,0] ≠ 0) :
    actualAxisPolynomial F n ≠ 0 := by
  intro h
  apply hp
  rw [← actualAxisPolynomial_eval, actualAxisPolynomial_succ, h, Polynomial.derivative_zero,
    Polynomial.eval_zero]

private def axisVariables {α : Type} (X : MvPolynomial α ℝ) : Fin 3 → MvPolynomial α ℝ :=
  ![X,0,0]

private theorem axisVariables_eval {α : Type} (X : MvPolynomial α ℝ) (v : α → ℝ) :
    (fun i => MvPolynomial.eval v (axisVariables X i)) = ![MvPolynomial.eval v X,0,0] := by
  funext i
  fin_cases i <;> simp [axisVariables]

def actualAxisRootRelation (k n : ℕ) (η : ℝ) : Set ((MonomialIndex k ⊕ Unit) → ℝ) :=
  {v | originalNormalPhase (v ∘ Sum.inl) n ![v (Sum.inr ()),0,0] = 0 ∧
    η ≤ |originalNormalPhase (v ∘ Sum.inl) (n+1) ![v (Sum.inr ()),0,0]|}

theorem actualAxisRootRelation_definable (k n : ℕ) (η : ℝ) :
    (univ : Set ℝ).Definable Language.ring (actualAxisRootRelation k n η) := by
  let α := MonomialIndex k ⊕ Unit
  let F : MonomialIndex k → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl i)
  let u : MvPolynomial α ℝ := MvPolynomial.X (Sum.inr ())
  have hz := realPolynomial_zero_definable (originalNormalValuePolynomial F (axisVariables u) n)
  have hp := polynomial_le_abs_definable (MvPolynomial.C η)
    (originalNormalValuePolynomial F (axisVariables u) (n+1))
  convert hz.inter hp using 1
  ext v
  simp only [actualAxisRootRelation, mem_setOf_eq, mem_inter_iff, originalNormalValuePolynomial_eval,
    MvPolynomial.eval_C, axisVariables_eval, F, u, MvPolynomial.eval_X, Function.comp_def]
  rfl

theorem actualAxisRootRelation_root {k n : ℕ} {η : ℝ} {F : CoefficientSpace k} {t : ℝ}
    (h : onAxis (actualAxisRootRelation k n η) F t) :
    (actualAxisPolynomial F n).eval t = 0 := by
  rw [actualAxisPolynomial_eval]
  exact h.1

theorem actualAxisRootRelation_ordinal {k n : ℕ} {η : ℝ} (hη : 0 < η)
    {F : CoefficientSpace k} {t : ℝ} (h : onAxis (actualAxisRootRelation k n η) F t) :
    ∃ b ≤ k-n, rootOrdinal (actualAxisRootRelation k n η) F t b := by
  have hp := actualAxisPolynomial_nonzero_of_pivot
    (abs_pos.mp (hη.trans_le h.2))
  obtain ⟨b, hdegree, ha⟩ := rootOrdinal_of_polynomial (actualAxisRootRelation k n η) F t
    (actualAxisPolynomial F n) hp (fun _ => actualAxisRootRelation_root)
  exact ⟨b, hdegree.trans (actualAxisPolynomial_degree F n), ha⟩

theorem actualAxisSlope_data_definable {α : Type} [Finite α] {k : ℕ}
    (F : MonomialIndex k → MvPolynomial α ℝ) (u a b η H : MvPolynomial α ℝ) (n : ℕ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      let e := MvPolynomial.eval v
      let f := fun i => e (F i)
      let x : PhysicalSpace := ![e u,0,0]
      let p := originalNormalPhase f (n+1) x
      originalNormalPhase f n x = 0 ∧ e η ≤ |p| ∧
      p*e a + fderiv ℝ (originalNormalPhase f n) x ![0,1,0] = 0 ∧
      p*e b + fderiv ℝ (originalNormalPhase f n) x ![0,0,1] = 0 ∧
      |e u| ≤ e H ∧ |e a| ≤ e H ∧ |e b| ≤ e H} := by
  let x := axisVariables u
  let G := originalNormalValuePolynomial F x n
  let J := originalNormalValuePolynomial F x (n+1)
  let y : Fin 3 → MvPolynomial α ℝ := ![0,1,0]
  let z : Fin 3 → MvPolynomial α ℝ := ![0,0,1]
  let Y := originalNormalFirstPolynomial F x y n
  let Z := originalNormalFirstPolynomial F x z n
  have hp0 := realPolynomial_zero_definable G
  have hp1 := polynomial_le_abs_definable η J
  have hp2 := realPolynomial_zero_definable (J*a+Y)
  have hp3 := realPolynomial_zero_definable (J*b+Z)
  have hU := polynomialAbs_le_definable u H
  have hA := polynomialAbs_le_definable a H
  have hB := polynomialAbs_le_definable b H
  convert hp0.inter (hp1.inter (hp2.inter (hp3.inter (hU.inter (hA.inter hB))))) using 1
  ext v
  have hy : (fun i => MvPolynomial.eval v (y i)) = ![0,1,0] := by
    funext i
    fin_cases i <;> simp [y]
  have hz : (fun i => MvPolynomial.eval v (z i)) = ![0,0,1] := by
    funext i
    fin_cases i <;> simp [z]
  simp only [mem_setOf_eq, mem_inter_iff, map_mul, map_add, G, J, Y, Z,
    originalNormalValuePolynomial_eval, originalNormalFirstPolynomial_eval,
    normalFirstForm_eq_fderiv, hy, hz, x, axisVariables_eval]

end PaperI.RankEntrySelection
