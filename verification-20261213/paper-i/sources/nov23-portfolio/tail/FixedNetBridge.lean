import tail.PhysicalRows
import PaperILean.FixedNetCoefficientStage
import PaperILean.CoefficientJetBounds

noncomputable section
namespace PaperI.RegularActualMixed

open FixedNetCoefficientStage
local instance {k : ℕ} : DecidableEq (MonomialIndex k) := Classical.decEq _

private theorem singlePolynomial {k : ℕ} (v : MonomialIndex k) :
    coefficientPolynomial (Pi.single v (1:ℝ)) =
      MvPolynomial.monomial (monomialExponent v) (1:ℝ) := by
  classical
  rw [coefficientPolynomial_eq_sum]
  simp only [Pi.single_apply]
  simp_rw [apply_ite]
  simp

private theorem originalMonomial {k : ℕ} (g : Fin 6 → ℝ) (v : MonomialIndex k) :
    affinePolynomialMap ![g 2,g 4,g 5] (originalUpperLinearMatrix g)
      (coefficientPolynomial (Pi.single v (1:ℝ))) = sampledPolynomial g (monomialExponent v) := by
  rw [singlePolynomial]
  unfold affinePolynomialMap sampledPolynomial
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp)]
  simp [Fin.prod_univ_three,affineCoordinate,originalUpperLinearMatrix, Fin.sum_univ_succ,
    add_comm, add_left_comm, add_assoc]

private theorem originalEntry {k : ℕ} (g : Fin 6 → ℝ) (v r : MonomialIndex k) :
    originalUpperCoefficientPullback (Pi.single v (1:ℝ)) g r =
      MvPolynomial.coeff (monomialExponent r) (sampledPolynomial g (monomialExponent v)) := by
  rw [← PaperI.coefficientPolynomial_coeff (originalUpperCoefficientPullback (Pi.single v (1:ℝ)) g) r]
  unfold originalUpperCoefficientPullback
  rw [polynomial_affineCoefficientMap, MvPolynomial.coeff_sub, originalMonomial, MvPolynomial.coeff_C,
    if_neg (Ne.symm (monomialExponent_ne_zero r)), sub_zero]

/-- The exact determinant on the existing fixed-net certificate's original
linear map, on the complete degree-k space modulo constants. -/
theorem fixedNet_sampleMinor {k m : ℕ} (h : Fin m → Fin 6 → ℝ)
    (rows : MonomialIndex k → Fin m × MonomialIndex k)
    (matched : ∀ r, (monomialExponent (rows r).2) 0 + (monomialExponent (rows r).2) 1 =
      monomialExponent r 0 + monomialExponent r 1) :
    LinearMap.det (sampleMinor k m h rows) =
      LinearMap.det (sampleMinor k m (fun s => eraseLower (h s)) rows) := by
  classical
  have mat (g : Fin m → Fin 6 → ℝ) :
      LinearMap.toMatrix' (sampleMinor k m g rows) =
        fun r v => MvPolynomial.coeff (monomialExponent (rows r).2)
          (sampledPolynomial (g (rows r).1) (monomialExponent v)) := by
    ext r v
    rw [LinearMap.toMatrix'_apply, sampleMinor_apply]
    have oneColumn : (fun j : MonomialIndex k => if j = v then (1:ℝ) else 0) = Pi.single v 1 := by
      funext j
      by_cases hj : j = v <;> simp [Pi.single_apply,hj]
    rw [oneColumn]
    change originalUpperCoefficientPullback (Pi.single v 1) (g (rows r).1) (rows r).2 = _
    exact originalEntry _ _ _
  simp only [← LinearMap.det_toMatrix',mat]
  exact physical_selected_minor monomialExponent (fun r => monomialExponent (rows r).2)
    (fun r => h (rows r).1) matched

#print axioms fixedNet_sampleMinor

end PaperI.RegularActualMixed
