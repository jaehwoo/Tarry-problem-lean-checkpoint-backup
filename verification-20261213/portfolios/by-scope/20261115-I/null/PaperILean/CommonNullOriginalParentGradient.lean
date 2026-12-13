import PaperILean.CommonNullOriginalScalarRoster
import PaperILean.PolynomialDerivativeCoefficients

/-! The original parent derivatives along the two null coframe axes are
literal linear coefficients of the complete tangent-normalized parent. -/

namespace PaperI.CommonNullAssignment

open MvPolynomial
open PaperI.BoundedCharacteristic
open PaperII.QuarticConnection (graphY graphZ tangentFrame)
open scoped ContDiff

noncomputable section

private def originalNullGraphLinear (c : Plane → ℝ) (p : Plane) : Plane →L[ℝ] PhysicalSpace :=
  ContinuousLinearMap.pi ![fderiv ℝ c p,ContinuousLinearMap.fst ℝ ℝ ℝ,
    ContinuousLinearMap.snd ℝ ℝ ℝ]

private theorem originalNullGraph_hasFDerivAt {c : Plane → ℝ} {p : Plane}
    (hc : DifferentiableAt ℝ c p) :
    HasFDerivAt (fun q : Plane => (![c q,q.1,q.2] : PhysicalSpace))
      (originalNullGraphLinear c p) p := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · exact hc.hasFDerivAt
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private theorem originalNullParent_hasFDerivAt {k : ℕ} (F : CoefficientSpace k)
    {c : Plane → ℝ} {p : Plane} (hc : DifferentiableAt ℝ c p) :
    HasFDerivAt (nullNormalScalar F c 0)
      ((polynomialDifferential (coefficientPolynomial F) ![c p,p.1,p.2]).comp
        (originalNullGraphLinear c p)) p := by
  have he : nullNormalScalar F c 0=(fun q : Plane => phase F ![c q,q.1,q.2]) := by
    funext q
    exact iteratedFDeriv_zero_apply _
  rw [he]
  exact (hasFDerivAt_phase F ![c p,p.1,p.2]).comp p (originalNullGraph_hasFDerivAt hc)

private theorem originalNullParent_deriv_from_frame {k : ℕ} (F : CoefficientSpace k)
    {c d : Plane → ℝ} {p u : Plane} (hc : DifferentiableAt ℝ c p) (j : Fin 3)
    (hpush : originalNullGraphLinear c p u =
      frameLinearMap (originalUpperLinearMatrix (tangentFrame c d p)) (Pi.single j 1)) :
    fderiv ℝ (nullNormalScalar F c 0) p u =
      coeff (Finsupp.single j 1)
        (coefficientPolynomial (originalUpperCoefficientPullback F (tangentFrame c d p))) := by
  let g := tangentFrame c d p
  let J := originalUpperCoefficientPullback F g
  have hc₀ : ![g 2,g 4,g 5] = (![c p,p.1,p.2] : PhysicalSpace) := rfl
  have h₁ := (hasFDerivAt_phase_affine k ![g 2,g 4,g 5] (originalUpperLinearMatrix g) F 0).fderiv
  rw [affinePoint_zero,hc₀] at h₁
  rw [(originalNullParent_hasFDerivAt F hc).fderiv,ContinuousLinearMap.comp_apply,hpush]
  change _ = coeff (Finsupp.single j 1) (coefficientPolynomial J)
  rw [← fderiv_evalPolynomial_zero_single]
  simp only [eval_coefficientPolynomial]
  exact (congrFun (congrArg DFunLike.coe h₁) (Pi.single j 1)).symm

private theorem pair_coframe_identity (Q : Plane →L[ℝ] ℝ) (g : ℝ) :
    Q (g,1) = g*Q (1,0)+Q (0,1) := by
  have h : (g,1) = g • ((1,0) : Plane)+(0,1) := by ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add,map_smul,smul_eq_mul]

/-- The actual physical derivatives retain the chain-rule contribution
from motion of the chosen normal root. -/
theorem nullOriginalParent_gradient_coefficients {k : ℕ} (F : CoefficientSpace k)
    {c d : Plane → ℝ} {p : Plane} (hc : DifferentiableAt ℝ c p) :
    let J := coefficientPolynomial (originalUpperCoefficientPullback F (tangentFrame c d p))
    fderiv ℝ (nullNormalScalar F c 0) p (1,0) = coeff (Finsupp.single 1 1) J ∧
    fderiv ℝ (nullNormalScalar F c 0) p (d p,1) = coeff (Finsupp.single 2 1) J := by
  dsimp only
  constructor
  · apply originalNullParent_deriv_from_frame (d:=d) F hc
    ext i
    fin_cases i <;> simp [originalNullGraphLinear,frameLinearMap_apply,originalUpperLinearMatrix,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ,tangentFrame,graphY,PaperII.QuarticConnection.graphPartial,
      Pi.single_apply]
  · apply originalNullParent_deriv_from_frame (d:=d) F hc
    ext i
    fin_cases i <;> simp [originalNullGraphLinear,frameLinearMap_apply,originalUpperLinearMatrix,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ,tangentFrame,graphY,graphZ,
      PaperII.QuarticConnection.graphPartial,Pi.single_apply]
    rw [pair_coframe_identity,add_comm]

private def linearMonomial (k : ℕ) (hk : 1≤k) (j : Fin 3) : MonomialIndex k :=
  ⟨fun i => if i=j then ⟨1,by omega⟩ else 0,by
    have hv (i : Fin 3) : (if i=j then (⟨1,by omega⟩ : Fin (k+1)) else 0).val =
        if i=j then 1 else 0 := by split <;> rfl
    have he : totalDegree (fun i => if i=j then ⟨1,by omega⟩ else 0 : BoundedExponent k) = 1 := by
      simp [totalDegree,hv]
    rw [he]
    exact ⟨le_rfl,hk⟩⟩

private theorem linearMonomial_exponent (k : ℕ) (hk : 1≤k) (j : Fin 3) :
    monomialExponent (linearMonomial k hk j) = Finsupp.single j 1 := by
  ext i
  by_cases h : i=j
  · subst i
    simp [linearMonomial]
  · simp [linearMonomial,Finsupp.single_apply,h,Ne.symm h]

/-- No bound for the value of the zero-order parent or for the absolute RQ
shear appears in the retained intrinsic gradient hypotheses. -/
theorem nullOriginalParent_gradient_bound {k : ℕ} (hk : 1≤k) (F : CoefficientSpace k)
    {c d : Plane → ℝ} {p : Plane} (hc : DifferentiableAt ℝ c p) {B : ℝ}
    (hB : coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d p))≤B) :
    |fderiv ℝ (nullNormalScalar F c 0) p (1,0)|≤B ∧
    |fderiv ℝ (nullNormalScalar F c 0) p (d p,1)|≤B := by
  let J := originalUpperCoefficientPullback F (tangentFrame c d p)
  have h (j : Fin 3) : |coeff (Finsupp.single j 1) (coefficientPolynomial J)|≤B := by
    rw [← linearMonomial_exponent k hk j,coefficientPolynomial_coeff]
    exact (abs_le_sqrt_sum_sq J _).trans hB
  obtain ⟨hy,hz⟩ := nullOriginalParent_gradient_coefficients (d:=d) F hc
  exact ⟨hy.symm ▸ h 1,hz.symm ▸ h 2⟩

end

end PaperI.CommonNullAssignment
