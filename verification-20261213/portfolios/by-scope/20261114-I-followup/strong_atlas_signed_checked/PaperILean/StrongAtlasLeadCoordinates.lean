import PaperILean.StrongAtlasRestrictionEntries

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

private def tangentDegree : (Fin 2 →₀ ℕ) →+ ℕ := Finsupp.weight (fun _ => 1)

private theorem rowExponent_zero : rowExponent 0 0 = 0 := by
  simp [rowExponent,QuadraticGridRestriction.rowExponent]

private theorem rowExponent_one_left : rowExponent 1 0 = Finsupp.single (0 : Fin 2) 1 := by
  simp [rowExponent,QuadraticGridRestriction.rowExponent]

private theorem rowExponent_one_right : rowExponent 0 1 = Finsupp.single (1 : Fin 2) 1 := by
  simp [rowExponent,QuadraticGridRestriction.rowExponent]

private theorem tangentDegree_readout (e : Fin 2 →₀ ℕ) : tangentDegree e = e 0+e 1 := by
  rw [← rowExponent_expand e]
  rw [show tangentDegree = Finsupp.weight (fun _ : Fin 2 => (1:ℕ)) from rfl,
    weight_rowExponent]
  simp [rowExponent_coordinates]

private theorem weightAtLeast_ordinary_of_small (m : ℕ) (P : BiPoly)
    (h : ∀ i j : ℕ, i+j < m → coeff (rowExponent i j) P = 0) :
    WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) m P := by
  intro e he
  simpa only [rowExponent_expand] using h (e 0) (e 1) (by
    rwa [← tangentDegree_readout e])

private theorem tangentTaylorPolynomial_constant (N : ℕ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) :
    coeff 0 (tangentTaylorPolynomial N f) = f 0 :=
  (DFunLike.congr_fun MvPolynomial.eval_zero _).symm.trans (tangentTaylorPolynomial_value N f hf)

private theorem tangentTaylorPolynomial_linear (N : ℕ) (hN : 1 ≤ N)
    (f : Tangent → ℝ) (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (a : Fin 2) :
    coeff (Finsupp.single a 1) (tangentTaylorPolynomial N f) = fderiv ℝ f 0 (Pi.single a 1) := by
  rw [← BinaryExternalJetTransport.fderiv_evalPolynomial_zero_single]
  have h := congrArg (fun T : Tangent[×1]→L[ℝ] ℝ => T (fun _ => Pi.single a 1))
    (tangentTaylorPolynomial_derivative N f hf 1 hN)
  simpa only [iteratedFDeriv_one_apply] using h

private theorem tangentTaylorPolynomial_order_two (N : ℕ) (hN : 1 ≤ N)
    (f : Tangent → ℝ) (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (hf0 : f 0 = 0) (hdf : fderiv ℝ f 0 = 0) :
    WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 2 (tangentTaylorPolynomial N f) := by
  apply weightAtLeast_ordinary_of_small
  intro i j hij
  have hi : i ≤ 1 := by omega
  have hj : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  · rw [rowExponent_zero,tangentTaylorPolynomial_constant N f hf,hf0]
  · rw [rowExponent_one_right,tangentTaylorPolynomial_linear N hN f hf 1,hdf]
    rfl
  · rw [rowExponent_one_left,tangentTaylorPolynomial_linear N hN f hf 0,hdf]
    rfl

private theorem tangentTaylorPolynomial_same_linear (N : ℕ) (hN : 1 ≤ N)
    (q : Tangent → Tangent) (hq : ContDiffAt ℝ (N : WithTop ℕ∞) q 0)
    (h0 : q 0 = 0) (h1 : HasFDerivAt q (ContinuousLinearMap.id ℝ Tangent) 0)
    (a : Fin 2) :
    WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 2
      (tangentTaylorPolynomial N (fun u => q u a) - X a) := by
  let f := fun u => q u a
  have hf := (contDiffAt_pi.mp hq) a
  let L : Tangent →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have hd : fderiv ℝ f 0 = L :=
    (L.hasFDerivAt.comp 0 h1).fderiv
  apply weightAtLeast_ordinary_of_small
  intro i j hij
  have hi : i ≤ 1 := by omega
  have hj : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  · rw [rowExponent_zero,coeff_sub,tangentTaylorPolynomial_constant N f hf]
    simp [f,h0]
  · rw [rowExponent_one_right,coeff_sub,tangentTaylorPolynomial_linear N hN f hf 1,hd]
    simp [L,coeff_single_X,Pi.single_apply,eq_comm]
  · rw [rowExponent_one_left,coeff_sub,tangentTaylorPolynomial_linear N hN f hf 0,hd]
    simp [L,coeff_single_X,Pi.single_apply,eq_comm]

private theorem tangentTaylorPolynomial_linear_lower (N : ℕ)
    (f : Tangent → ℝ) (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) (h0 : f 0=0) :
    WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 1 (tangentTaylorPolynomial N f) := by
  apply weightAtLeast_ordinary_of_small
  intro i j hij
  have hi : i=0 := by omega
  have hj : j=0 := by omega
  subst i j
  rw [rowExponent_zero,tangentTaylorPolynomial_constant N f hf,h0]

private theorem coeff_quadraticGraph (A B C' : ℝ) (i j : ℕ) :
    coeff (rowExponent i j) (quadraticGraph A B C') =
      (if i=2 ∧ j=0 then A else 0) + (if i=1 ∧ j=1 then B else 0) +
      (if i=0 ∧ j=2 then C' else 0) := by
  classical
  have hQ : quadraticGraph A B C' =
      monomial (rowExponent 2 0) A + monomial (rowExponent 1 1) B +
      monomial (rowExponent 0 2) C' := by
    unfold quadraticGraph
    rw [X_pow_eq_monomial,X_pow_eq_monomial]
    simp [rowExponent,QuadraticGridRestriction.rowExponent,MvPolynomial.X,
      C_mul_monomial,monomial_mul]
  rw [hQ]
  simp only [coeff_add,coeff_monomial]
  have hiff (a b : ℕ) : rowExponent a b = rowExponent i j ↔ i=a ∧ j=b := by
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · simpa only [(rowExponent_coordinates _ _).1] using
          congrArg (fun e : Fin 2 →₀ ℕ => e 0) h.symm
      · simpa only [(rowExponent_coordinates _ _).2] using
          congrArg (fun e : Fin 2 →₀ ℕ => e 1) h.symm
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [hiff]

private theorem tangentTaylorPolynomial_same_quadratic (N : ℕ) (hN : 2 ≤ N)
    (f : Tangent → ℝ) (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (hf0 : f 0 = 0) (hdf : fderiv ℝ f 0 = 0) :
    let A := spatialTaylorCoeff 2 0 f
    let B := spatialTaylorCoeff 1 1 f
    let C' := spatialTaylorCoeff 0 2 f
    WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 3
      (tangentTaylorPolynomial N f - quadraticGraph A B C') := by
  dsimp only
  apply weightAtLeast_ordinary_of_small
  intro i j hij
  rw [coeff_sub,coeff_quadraticGraph]
  by_cases h : i+j=2
  · rw [coeff_tangentTaylorPolynomial _ _ hf _ _ (by omega)]
    have he : (i=0 ∧ j=2) ∨ (i=1 ∧ j=1) ∨ (i=2 ∧ j=0) := by omega
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [if_neg (by decide : ¬((0:ℕ)=2 ∧ 2=0)),
        if_neg (by decide : ¬((0:ℕ)=1 ∧ 2=1)),if_pos (by decide : (0:ℕ)=0 ∧ 2=2)]
      ring
    · rw [if_neg (by decide : ¬((1:ℕ)=2 ∧ 1=0)),
        if_pos (by decide : (1:ℕ)=1 ∧ 1=1),if_neg (by decide : ¬((1:ℕ)=0 ∧ 1=2))]
      ring
    · rw [if_pos (by decide : (2:ℕ)=2 ∧ 0=0),
        if_neg (by decide : ¬((2:ℕ)=1 ∧ 0=1)),if_neg (by decide : ¬((2:ℕ)=0 ∧ 0=2))]
      ring
  · have hlt : i+j<2 := by omega
    have hz := tangentTaylorPolynomial_order_two N (by omega) f hf hf0 hdf
      (rowExponent i j) (by rw [weight_rowExponent]; simpa using hlt)
    rw [hz]
    have hA : ¬(i=2 ∧ j=0) := by omega
    have hB : ¬(i=1 ∧ j=1) := by omega
    have hC : ¬(i=0 ∧ j=2) := by omega
    rw [if_neg hA,if_neg hB,if_neg hC]
    ring

/-- The actual normalized germ has exactly the leading weights required by
the ordinary filtration, including before the weighted specialization. -/
theorem actualTaylor_leading_grades (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (e : SelectedRow w D ≃ IteratedNormalFiltrationBasis.FullIndex D)
    (g : Tangent → ℝ) (q : Tangent → Tangent)
    (hg : ContDiffAt ℝ (2*D : ℕ) g 0) (hg0 : g 0=0) (hg1 : fderiv ℝ g 0=0)
    (hq : ContDiffAt ℝ (2*D : ℕ) q 0) (hq0 : q 0=0)
    (hq1 : HasFDerivAt q (ContinuousLinearMap.id ℝ Tangent) 0) :
    let V := fun a : Fin 3 => tangentTaylorPolynomial (2*D) (fun u => (![g u,q u 0,q u 1] : Fin 3 → ℝ) a)
    atlasDet e (substitutedRestrictionMatrix D w V) =
      atlasDet e (substitutedRestrictionMatrix D w (quadraticCoordinates
        (spatialTaylorCoeff 2 0 g) (spatialTaylorCoeff 1 1 g) (spatialTaylorCoeff 0 2 g))) := by
  dsimp only
  apply substitutedRestriction_ordinaryGrade_transfer D hD w e
  · exact tangentTaylorPolynomial_order_two _ (by omega) g hg hg0 hg1
  · exact tangentTaylorPolynomial_linear_lower _ _ ((contDiffAt_pi.mp hq) 0) (by simp [hq0])
  · exact tangentTaylorPolynomial_linear_lower _ _ ((contDiffAt_pi.mp hq) 1) (by simp [hq0])
  · exact tangentTaylorPolynomial_same_quadratic _ (by omega) g hg hg0 hg1
  · exact tangentTaylorPolynomial_same_linear _ (by omega) q hq hq0 hq1 0
  · exact tangentTaylorPolynomial_same_linear _ (by omega) q hq hq0 hq1 1

end PaperI.StrongAtlas
