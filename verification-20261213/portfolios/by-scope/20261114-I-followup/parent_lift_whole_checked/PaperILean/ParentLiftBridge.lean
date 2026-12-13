import PaperILean.StrongAtlasSelectedJacobians
import PaperILean.DerivativeAtlasClosure
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

namespace PaperI.ParentLift

open MvPolynomial Filter Matrix
open scoped Topology
open IteratedNormalFiltrationBasis
open StrongAtlasActualConstantColumn
open DifferentiationCoefficientChange (GIndex)
open DerivativeAtlasGraphParameter (GSpace gPart)

attribute [local irreducible] IteratedNormalFiltrationBasis.fullPolynomial normalValue
  coefficientPolynomial DifferentiationCoefficientChange.dX

def derivativeIndex (k r : ℕ) (hrk : r ≤ k) : FullIndex (k-r) ≃ GIndex k r where
  toFun a := ⟨a.val, by
    have ha := a.property
    simp only [DifferentiationCoefficientChange.degree, Fin.sum_univ_three]
    change a.val 0+a.val 1+a.val 2+2 ≤ k-r+2 at ha
    omega⟩
  invFun a := ⟨a.val, by
    have ha := a.property
    simp only [DifferentiationCoefficientChange.degree, Fin.sum_univ_three] at ha
    change a.val 0+a.val 1+a.val 2+2 ≤ k-r+2
    omega⟩
  left_inv a := Subtype.ext rfl
  right_inv a := Subtype.ext rfl

def derivativeCoeffEquiv (k r : ℕ) (hrk : r ≤ k) :
    GSpace k r ≃L[ℝ] FullCoefficients (k-r) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (derivativeIndex k r hrk)).toContinuousLinearEquiv

theorem sourceDegree (e : Fin 3 →₀ ℕ) :
    e.sum (fun _ n => n) = e 0+e 1+e 2 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]

private theorem derivativeCoeff_readout (k r : ℕ) (hr : 1≤r)
    (F : CoefficientSpace k) (q : GIndex k r) :
    gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F) q =
      coeff (DifferentiationCoefficientChange.expOf q.val)
        (DifferentiationCoefficientChange.dX r (coefficientPolynomial F)) := by
  change DifferentiationCoefficientChange.actualCoefficientMap k r F (.inl q) = _
  unfold DifferentiationCoefficientChange.actualCoefficientMap
    DifferentiationCoefficientChange.polynomialOutputs
  simp only [LinearMap.comp_apply, LinearMap.pi_apply,
    DifferentiationCoefficientChange.rowLinearMap, MvPolynomial.lcoeff_apply]
  unfold coefficientPolynomial
  rfl

private theorem fullCoeff_readout (D : ℕ) (R : FullCoefficients D) (e : FullIndex D) :
    coeff (QuadraticMonomialSpan.sourceExponent e.val) (fullPolynomial D R).val = R e := by
  have h := fullCoefficientEquiv_apply D (fullPolynomial D R) e
  rw [← h, fullPolynomial, LinearEquiv.apply_symm_apply]

theorem derivativePolynomial (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (F : CoefficientSpace k) :
    (fullPolynomial (k-r) (derivativeCoeffEquiv k r hrk
      (gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F)))).val =
    DifferentiationCoefficientChange.dX r (coefficientPolynomial F) := by
  classical
  let G := gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F)
  let Q := fullPolynomial (k-r) (derivativeCoeffEquiv k r hrk G)
  apply MvPolynomial.ext
  intro e
  by_cases he : e 0+e 1+e 2 ≤ k-r
  · let q : FullIndex (k-r) := ⟨fun i => e i, by
      change e 0+e 1+e 2+2 ≤ k-r+2
      omega⟩
    have hex : QuadraticMonomialSpan.sourceExponent q.val = e := by
      ext i
      fin_cases i <;> simp [QuadraticMonomialSpan.sourceExponent, q, Finsupp.single_apply]
    have hx : DifferentiationCoefficientChange.expOf (derivativeIndex k r hrk q).val = e := by
      ext i
      rfl
    have h := fullCoeff_readout (k-r) (derivativeCoeffEquiv k r hrk G) q
    rw [hex] at h
    change coeff e Q.val = _
    rw [h]
    exact (derivativeCoeff_readout k r hr F (derivativeIndex k r hrk q)).trans
      (congrArg (fun e => coeff e (DifferentiationCoefficientChange.dX r (coefficientPolynomial F))) hx)
  · have hQ : e ∉ Q.val.support := by
      intro hm
      have hp := (mem_restrictTotalDegree _ _ _).mp Q.property
      have hd := (MvPolynomial.le_totalDegree hm).trans hp
      rw [sourceDegree] at hd
      exact he hd
    have hx : k < (∑ i : Fin 3, e i)+r := by
      rw [Fin.sum_univ_three]
      omega
    change coeff e Q.val = _
    rw [show coeff e Q.val = 0 by simpa only [MvPolynomial.mem_support_iff, not_not] using hQ,
      DifferentiationCoefficientChange.coeff_dX_outside_degree r k _
        (coefficientPolynomial_totalDegree F) e hx]

theorem dX_eq_normalDerivative (r : ℕ) (Q : MvPolynomial (Fin 3) ℝ) :
    DifferentiationCoefficientChange.dX r Q = NormalFiltrationAction.normalDerivative r Q := by
  induction r with
  | zero => unfold DifferentiationCoefficientChange.dX NormalFiltrationAction.normalDerivative; rfl
  | succ r ih =>
    rw [DifferentiationCoefficientChange.dX_succ, ih]
    exact (Function.iterate_succ_apply' (MvPolynomial.pderiv (0 : Fin 3)) r Q).symm

theorem derivativeNormal (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (F : CoefficientSpace k) (j : ℕ) (u : Fin 3 → ℝ) :
    normalValue (k-r) (derivativeCoeffEquiv k r hrk
      (gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F))) j u =
    originalNormalPhase F (r+j) u := by
  unfold normalValue
  rw [derivativePolynomial k r hr hrk, DerivativeAtlasGraphParameter.normalPhase_eq_eval_dX,
    DerivativeAtlasTriangular.dX_add, dX_eq_normalDerivative r, dX_eq_normalDerivative j]

theorem character_sum (k r : ℕ) (hr : r ≤ k) :
    chi (k-r) + ∑ j : Fin r, (k-j.val+2).choose 3 = chi k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsub : k-r = (k-(r+1))+1 := by omega
    have hp : chi (k-(r+1)) + (k-r+2).choose 3 = chi (k-r) := by
      unfold chi
      rw [show k-r+2 = k-(r+1)+3 by omega, show k-r+3 = (k-(r+1)+3).succ by omega]
      have hc := Nat.choose_succ_succ (k-(r+1)+3) 3
      simpa only [add_comm] using hc.symm
    rw [Fin.sum_univ_castSucc]
    change chi (k-(r+1)) + ((∑ j : Fin r, (k-j.val+2).choose 3)+(k-r+2).choose 3) = chi k
    rw [add_comm (∑ j : Fin r, (k-j.val+2).choose 3), ← add_assoc, hp]
    exact ih (by omega)

end PaperI.ParentLift
