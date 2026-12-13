import PaperILean.OriginalGaussLiftRootRegularity
import PaperILean.OriginalGaussJointPolynomial
import PaperILean.OriginalHaarOrbitPolynomial
import PaperILean.CylindricalSectionAlgebra

/-! Polynomial atoms for the rational Gauss readout from the original lift.
All original phase coefficients and absolute frame coordinates are included. -/
noncomputable section
open scoped BigOperators
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussLiftCoordinates (k : ℕ) := OriginalGaussParameters k ⊕ Fin 2

def originalGaussLiftCoordinatesPack {k : ℕ} (F : CoefficientSpace k)
    (a w : OriginalGaussPlane) : OriginalGaussLiftCoordinates k → ℝ :=
  Sum.elim (Sum.elim F a) w

def originalGaussJointSecondPartial (k n : ℕ) (i j : Fin 3) :
    MvPolynomial (OriginalGaussLiftCoordinates k) ℝ :=
  originalGaussJointLinearPolynomial k ((MvPolynomial.pderiv i).toLinearMap.comp
    ((MvPolynomial.pderiv j).toLinearMap.comp (originalNormalLinear n)))

theorem originalGaussJointSecondPartial_eval {k : ℕ} (F : CoefficientSpace k)
    (n : ℕ) (a w : OriginalGaussPlane) (i j : Fin 3) :
    MvPolynomial.eval (originalGaussLiftCoordinatesPack F a w) (originalGaussJointSecondPartial k n i j) =
      fderiv ℝ (fderiv ℝ (originalNormalPhase F n)) ![w 0,w 1,a 1] (Pi.single i 1) (Pi.single j 1) := by
  let G := originalNormalPhase F n
  let x : PhysicalSpace := ![w 0,w 1,a 1]
  let Q := MvPolynomial.pderiv j (originalNormalPolynomial F n)
  have hPa : (![a 0,a 1] : OriginalGaussPlane)=a := by ext t; fin_cases t <;> rfl
  have hP := originalGaussJointLinearPolynomial_eval
    ((MvPolynomial.pderiv i).toLinearMap.comp
      ((MvPolynomial.pderiv j).toLinearMap.comp (originalNormalLinear n))) F (a 0) (a 1) w
  rw [hPa] at hP
  simp only [LinearMap.comp_apply,originalNormalLinear_apply] at hP
  have hpoly : ∀ u, fderiv ℝ G u (Pi.single j 1) = MvPolynomial.eval u Q :=
    fun u => originalNormalPhase_partial F n u j
  have heq : (fun u => fderiv ℝ G u (Pi.single j 1)) = fun u => MvPolynomial.eval u Q :=
    funext hpoly
  have hD : DifferentiableAt ℝ (fderiv ℝ G) x := by
    exact (((originalNormalPhase_contDiff F n 2).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num)).differentiableAt
  have hEval := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1) x)).fderiv
  have hx : fderiv ℝ (fun u => fderiv ℝ G u (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ G) x (Pi.single i 1) (Pi.single j 1) := by
    rw [hEval]
    simp
  rw [heq,fderiv_evalPolynomial_single] at hx
  exact hP.trans hx

private def gaussRelativeCoeffPolynomial (k : ℕ) (i : MonomialIndex k) :
    MvPolynomial (MonomialIndex k ⊕ Fin 6) ℝ := by
  classical
  exact ∑ j : MonomialIndex k, MvPolynomial.X (Sum.inl j) *
    MvPolynomial.rename Sum.inr (OriginalHaarOrbitPolynomial.orbitPolynomial (Pi.single j 1) i)

theorem originalGauss_joint_coefficient_pullback_polynomial (k : ℕ) :
    ∃ Q : MonomialIndex k → MvPolynomial (MonomialIndex k ⊕ Fin 6) ℝ,
      ∀ F g i, MvPolynomial.eval (Sum.elim F g) (Q i) = originalUpperCoefficientPullback F g i := by
  classical
  refine ⟨gaussRelativeCoeffPolynomial k,?_⟩
  intro F g i
  have hF : F = ∑ j : MonomialIndex k, F j • (Pi.single j 1 : CoefficientSpace k) := by
    ext a
    simp [Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  let A := affineCoefficientMap k ![g 2,g 4,g 5] (originalUpperLinearMatrix g)
  change _ = A F i
  conv_rhs => rw [hF]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [gaussRelativeCoeffPolynomial,map_sum,map_mul,MvPolynomial.eval_X,
    Sum.elim_inl,MvPolynomial.eval_rename]
  apply Finset.sum_congr rfl
  intro j _
  have he : Sum.elim F g ∘ Sum.inr = g := rfl
  rw [he,OriginalHaarOrbitPolynomial.orbitPolynomial_eval]
  rfl

theorem originalGauss_joint_coefficient_pullback_definable (k : ℕ) :
    (univ : Set ℝ).Definable Language.ring
      (selectedFunctionGraph (univ : Set ((MonomialIndex k ⊕ Fin 6) → ℝ))
        (fun x => originalUpperCoefficientPullback (x ∘ Sum.inl) (x ∘ Sum.inr))) := by
  obtain ⟨Q,hQ⟩ := originalGauss_joint_coefficient_pullback_polynomial k
  have hh : ∀ x : (MonomialIndex k ⊕ Fin 6) → ℝ,
      (fun i => MvPolynomial.eval x (Q i)) =
        originalUpperCoefficientPullback (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    intro x
    ext i
    have he : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      ext j
      cases j <;> rfl
    rw [← he]
    exact hQ _ _ i
  simpa only [funext hh] using cad_selectedGraph_polynomial Set.definable_univ Q

end PaperI
