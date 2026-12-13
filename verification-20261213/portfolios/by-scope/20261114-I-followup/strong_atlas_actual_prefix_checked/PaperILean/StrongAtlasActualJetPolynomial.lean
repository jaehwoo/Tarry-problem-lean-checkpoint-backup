import PaperILean.StrongAtlasRootJetPolynomial
import PaperILean.StrongAtlasRestrictionEntries

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex fullPolynomial fullCoefficientEquiv)
open QuadraticGridRestriction (sourceMonomial)

theorem fullPolynomial_monomial_sum (D : ℕ) (F : FullCoefficients D) :
    (fullPolynomial D F).val = ∑ c : FullIndex D,
      monomial (Finsupp.equivFunOnFinite.symm c.val) (F c) := by
  classical
  have hF : F = ∑ c : FullIndex D, (F c) • (Pi.single c (1 : ℝ) : FullCoefficients D) := by
    ext c
    simp [Finset.sum_apply, Pi.single_apply, ite_mul]
  let L := (fullCoefficientEquiv D).symm.toLinearMap
  have h := congrArg (fun G : FullCoefficients D => (L G).val) hF
  change (fullPolynomial D F).val =
    (L (∑ c : FullIndex D, (F c) • (Pi.single c (1 : ℝ) : FullCoefficients D))).val at h
  rw [h, map_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul]
  change (F c) • (fullPolynomial D (Pi.single c (1 : ℝ))).val = _
  rw [fullPolynomial_single]
  rw [sourceMonomial, monomial_eq, Algebra.smul_def, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Finsupp.equivFunOnFinite_symm_apply_toFun]

theorem specialize_fullPolynomial_parameters {α : Type} (D : ℕ) (index : FullIndex D → α)
    (v : α → ℝ) :
    map (eval v) (rootJetParametricPolynomial
      (fun c : FullIndex D => Finsupp.equivFunOnFinite.symm c.val) index) =
        (fullPolynomial D (fun c => v (index c))).val := by
  rw [specialize_rootJetParametricPolynomial, fullPolynomial_monomial_sum]

end PaperI.StrongAtlas
