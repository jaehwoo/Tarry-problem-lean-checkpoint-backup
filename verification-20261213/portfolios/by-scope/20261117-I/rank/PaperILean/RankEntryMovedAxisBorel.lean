import PaperILean.RankEntryMovedAxisFormat
import PaperILean.RankEntryTangentComparison

/-! Borel normalizing frames on the original complete moved-axis relation.
The original physical entries, label index and weight are retained. -/

noncomputable section
namespace PaperI.RankEntrySelection

open Set FullParentCore RankEntryTangentComparison RankEntryActualAxis

def movedAxisCandidates (k : ℕ) (P Q ε : ℝ) (m : Fin (k/2+1)) :=
  movedAxisWindowRelation k m.val P Q ε

abbrev MovedAxisDomain (k : ℕ) (P Q ε : ℝ) (m : Fin (k/2+1)) :=
  firstOrderDomain (movedAxisCandidates k P Q ε) m

def actualPhaseCoordinates {k : ℕ} (x : AugmentedCoordinateIndex k → ℝ) : CoefficientSpace k :=
  x ∘ Sum.inl

def rawMovedAxisNormalizer {k : ℕ} (n : ℕ) (x : AugmentedCoordinateIndex k → ℝ)
    (w : MovedAxisWitnessIndex k → ℝ) : Fin 6 → ℝ :=
  let F := actualPhaseCoordinates x
  let v := w (Sum.inr 1)
  RankEntryModelShift.normalFrame v (tangentSlope F n v eY) (tangentSlope F n v eZ)

private theorem axisTangentSlope_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {F : Ω → CoefficientSpace k} {u : Ω → ℝ}
    (hF : Measurable F) (hu : Measurable u) (n : ℕ) (d : PhysicalSpace) :
    Measurable (fun x => tangentSlope (F x) n (u x) d) := by
  let ι := MonomialIndex k ⊕ Unit
  let C : MonomialIndex k → MvPolynomial ι ℝ := fun i => MvPolynomial.X (Sum.inl i)
  let X : Fin 3 → MvPolynomial ι ℝ := ![MvPolynomial.X (Sum.inr ()),0,0]
  let D : Fin 3 → MvPolynomial ι ℝ := fun i => MvPolynomial.C (d i)
  let z : Ω → (ι → ℝ) := fun x => Sum.elim (F x) (fun _ => u x)
  have hz : Measurable z := by
    apply measurable_pi_lambda
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp hF
    | inr i => exact hu
  have hA (x : Ω) : (fun i => MvPolynomial.eval (z x) (C i))=F x := by
    funext i
    simp [C,z]
  have hU (x : Ω) : (fun i => MvPolynomial.eval (z x) (X i))=axis (u x) := by
    funext i
    fin_cases i <;> simp [X,axis,z]
  have hD (x : Ω) : (fun i => MvPolynomial.eval (z x) (D i))=d := by
    funext i
    simp [D]
  let p := originalNormalFirstPolynomial C X D n
  let q := originalNormalValuePolynomial C X (n+1)
  have hp : Measurable (fun x => MvPolynomial.eval (z x) p) := p.continuous_eval.measurable.comp hz
  have hq : Measurable (fun x => MvPolynomial.eval (z x) q) := q.continuous_eval.measurable.comp hz
  convert hp.neg.div hq using 1
  funext x
  simp only [tangentSlope,p,q,originalNormalFirstPolynomial_eval, originalNormalValuePolynomial_eval,
    normalFirstForm_eq_fderiv, hA, hU, hD, Pi.neg_apply, Pi.div_apply]

private theorem movedAxisWitness_actual_root {k m : ℕ} {P Q ε : ℝ}
    {x : AugmentedCoordinateIndex k → ℝ} {w : MovedAxisWitnessIndex k → ℝ}
    (hw : Sum.elim x w ∈ movedAxisWindowRelation k m P Q ε) :
    onAxis (actualAxisRootRelation k (m-1) (1/(2*Q))) (actualPhaseCoordinates x) (w (Sum.inr 1)) := by
  rcases hw with ⟨_,_,_,_,_,_,_,_,_,_,hr⟩
  exact hr

private theorem movedAxisCandidate_finite_roots (k : ℕ) (P Q ε : ℝ) (hQ : 0 < Q)
    (m : Fin (k/2+1)) (x : AugmentedCoordinateIndex k → ℝ) :
    (rootValues (movedAxisCandidates k P Q ε m) (Sum.inr 1) x).Finite := by
  let p := actualAxisPolynomial (actualPhaseCoordinates x) (m.val-1)
  by_cases hp : p=0
  · have hempty : rootValues (movedAxisCandidates k P Q ε m) (Sum.inr 1) x=∅ := by
      ext v
      constructor
      · rintro ⟨w,hw,_⟩
        have h := movedAxisWitness_actual_root (show Sum.elim x w ∈ movedAxisWindowRelation k m.val P Q ε from hw)
        have hη : 0 < 1/(2*Q) := by positivity
        exact (actualAxisPolynomial_nonzero_of_pivot (abs_pos.mp (hη.trans_le h.2)) hp).elim
      · exact False.elim
    simp [hempty]
  · exact rootValues_finite_of_polynomial _ _ x p hp (fun w hw =>
      actualAxisRootRelation_root (movedAxisWitness_actual_root
        (show Sum.elim x w ∈ movedAxisWindowRelation k m.val P Q ε from hw)))

theorem movedAxis_normalizer_borel {k : ℕ} {P Q ε : ℝ}
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hP : 2 ≤ P) (hQ : 0 < Q) (hε : 0 < ε) (m : Fin (k/2+1)) :
    ∃ select : MovedAxisDomain k P Q ε m → MovedAxisWitnessIndex k → ℝ,
      Measurable select ∧
      (∀ x, Sum.elim x.val (select x) ∈ movedAxisWindowRelation k m.val P Q ε ∧
        (∀ j < m, x.val ∉ projectionDomain (movedAxisCandidates k P Q ε j)) ∧
        ∀ w, Sum.elim x.val w ∈ movedAxisWindowRelation k m.val P Q ε →
          select x (Sum.inr 1) ≤ w (Sum.inr 1)) ∧
      Measurable (fun x => rawMovedAxisNormalizer (m.val-1) x.val (select x)) ∧
      (∀ x, ∃ b ≤ k-(m.val-1),
        rootOrdinal (actualAxisRootRelation k (m.val-1) (1/(2*Q)))
          (actualPhaseCoordinates x.val) (select x (Sum.inr 1)) b) ∧
      ∀ b, MeasurableSet {x : MovedAxisDomain k P Q ε m |
        rootOrdinal (actualAxisRootRelation k (m.val-1) (1/(2*Q)))
          (actualPhaseCoordinates x.val) (select x (Sum.inr 1)) b} := by
  obtain ⟨sel, hsel, hdata⟩ := first_order_least_root_borel hQE hHardt
    (movedAxisCandidates k P Q ε) (Sum.inr 1) (fun j =>
      movedAxisWindowRelation_definable k j.val hP hε) (movedAxisCandidate_finite_roots k P Q ε hQ) m
  let Ω := MovedAxisDomain k P Q ε m
  let F : Ω → CoefficientSpace k := fun x => actualPhaseCoordinates x.val
  let v : Ω → ℝ := fun x => sel x (Sum.inr 1)
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (Sum.inl i)).comp measurable_subtype_coe
  have hv : Measurable v := (measurable_pi_apply _).comp hsel
  have hY := axisTangentSlope_measurable hF hv (m.val-1) eY
  have hZ := axisTangentSlope_measurable hF hv (m.val-1) eZ
  refine ⟨sel, hsel, hdata, ?_, ?_, ?_⟩
  · apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [rawMovedAxisNormalizer, RankEntryModelShift.normalFrame] <;>
      first | exact hY | exact hZ | exact hv
  · intro x
    exact actualAxisRootRelation_ordinal (by positivity)
      (movedAxisWitness_actual_root (hdata x).1)
  · intro b
    let z : Ω → (MonomialIndex k ⊕ Unit → ℝ) := fun x => Sum.elim (F x) (fun _ => v x)
    have hz : Measurable z := by
      apply measurable_pi_lambda
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp hF
      | inr i => exact hv
    have H := rootOrdinal_measurable hQE
      (actualAxisRootRelation k (m.val-1) (1/(2*Q)))
      (actualAxisRootRelation_definable k (m.val-1) (1/(2*Q))) b
    exact hz H

theorem movedAxis_normalizer_index_weight {k : ℕ} {P Q ε : ℝ} (m : Fin (k/2+1))
    {J : Type*} [MeasurableSpace J] (j : J) (weight : J → ℝ)
    {select : MovedAxisDomain k P Q ε m → MovedAxisWitnessIndex k → ℝ}
    (h : Measurable (fun x => rawMovedAxisNormalizer (m.val-1) x.val (select x))) :
    Measurable (fun x => ((j,weight j),rawMovedAxisNormalizer (m.val-1) x.val (select x))) :=
  measurable_const.prodMk h

end PaperI.RankEntrySelection
