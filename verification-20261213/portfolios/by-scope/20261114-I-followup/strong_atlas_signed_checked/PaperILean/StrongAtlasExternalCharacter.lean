import PaperILean.StrongAtlasRestrictionEntries
import PaperILean.StrongAtlasFiniteJetCoordinates
import PaperILean.GeneralAffineCharacter

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial Matrix
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex fullPolynomial fullCoefficientEquiv)

def tangentialMatrix (M : Tangent →L[ℝ] Tangent) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => M (Pi.single b 1) a

def physicalLinearMatrix (M : Tangent →L[ℝ] Tangent) : Matrix (Fin 3) (Fin 3) ℝ :=
  let B := tangentialMatrix M
  !![1,0,0;0,B 0 0,B 0 1;0,B 1 0,B 1 1]

theorem physicalLinearMatrix_det (M : Tangent →L[ℝ] Tangent) :
    (physicalLinearMatrix M).det = (tangentialMatrix M).det := by
  rw [Matrix.det_fin_three,Matrix.det_fin_two]
  simp [physicalLinearMatrix]

private theorem tangentialMatrix_mulVec (M : Tangent →L[ℝ] Tangent) (x : Tangent) :
    tangentialMatrix M *ᵥ x = M x := by
  have hx : (∑ a : Fin 2, x a • (Pi.single a 1 : Tangent)) = x := by
    ext i
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  ext i
  conv_rhs => rw [← hx]
  simp only [mulVec,dotProduct,tangentialMatrix,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem physicalMatrix_coordinate_action (M : Tangent →L[ℝ] Tangent) (x : ℝ) (v : Tangent) :
    affinePoint 0 (physicalLinearMatrix M) (![x,v 0,v 1] : Fin 3 → ℝ) =
      ![x,(M v) 0,(M v) 1] := by
  have h0 := congrArg (fun V : Tangent => V 0) (tangentialMatrix_mulVec M v)
  have h1 := congrArg (fun V : Tangent => V 1) (tangentialMatrix_mulVec M v)
  ext i
  fin_cases i
  · simp [affinePoint,physicalLinearMatrix,Fin.sum_univ_succ]
  · simpa [affinePoint,physicalLinearMatrix,mulVec,dotProduct,Fin.sum_univ_succ] using h0
  · simpa [affinePoint,physicalLinearMatrix,mulVec,dotProduct,Fin.sum_univ_succ] using h1

private theorem physicalCoordinate_pderiv (M : Tangent →L[ℝ] Tangent) (i : Fin 3) :
    pderiv 0 (affineCoordinate 0 (physicalLinearMatrix M) i) =
      pderiv 0 (X i : TriPoly) := by
  fin_cases i <;>
    simp [affineCoordinate,physicalLinearMatrix,Fin.sum_univ_succ,pderiv_X_of_ne,
      pderiv_X,Derivation.leibniz,MvPolynomial.smul_eq_C_mul]

private theorem normal_pderiv_affine_commute (M : Tangent →L[ℝ] Tangent) (P : TriPoly) :
    pderiv 0 (affinePolynomialMap 0 (physicalLinearMatrix M) P) =
      affinePolynomialMap 0 (physicalLinearMatrix M) (pderiv 0 P) := by
  let B := physicalLinearMatrix M
  change pderiv 0 (aeval (affineCoordinate 0 B) P) =
    aeval (affineCoordinate 0 B) (pderiv 0 P)
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C,algebraMap_eq]
  | add P Q hP hQ => rw [map_add,map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,aeval_X,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,hP,
      aeval_X,physicalCoordinate_pderiv]
    by_cases hi : i = 0
    · subst i
      simp [pderiv_X_self]
    · simp [pderiv_X_of_ne hi]

theorem normalDerivative_affine_commute (M : Tangent →L[ℝ] Tangent) (r : ℕ) (P : TriPoly) :
    NormalFiltrationAction.normalDerivative r (affinePolynomialMap 0 (physicalLinearMatrix M) P) =
      affinePolynomialMap 0 (physicalLinearMatrix M)
        (NormalFiltrationAction.normalDerivative r P) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (pderiv (0 : Fin 3))^[r+1] (affinePolynomialMap 0 (physicalLinearMatrix M) P) =
      affinePolynomialMap 0 (physicalLinearMatrix M) ((pderiv (0 : Fin 3))^[r+1] P)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change pderiv 0 (NormalFiltrationAction.normalDerivative r
      (affinePolynomialMap 0 (physicalLinearMatrix M) P)) =
      affinePolynomialMap 0 (physicalLinearMatrix M)
        (pderiv 0 (NormalFiltrationAction.normalDerivative r P))
    rw [ih,normal_pderiv_affine_commute]

def fullAffineMap (D : ℕ) (M : Tangent →L[ℝ] Tangent) :
    FullCoefficients D →ₗ[ℝ] FullCoefficients D :=
  (fullCoefficientEquiv D).toLinearMap ∘ₗ
    affineBoundedMap D 0 (physicalLinearMatrix M) ∘ₗ (fullCoefficientEquiv D).symm.toLinearMap

theorem fullAffineMap_polynomial (D : ℕ) (M : Tangent →L[ℝ] Tangent) (F : FullCoefficients D) :
    (fullPolynomial D (fullAffineMap D M F)).val =
      affinePolynomialMap 0 (physicalLinearMatrix M) (fullPolynomial D F).val := by
  change ((fullCoefficientEquiv D).symm ((fullCoefficientEquiv D)
    ((affineBoundedMap D 0 (physicalLinearMatrix M)) ((fullCoefficientEquiv D).symm F)))).val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private def constAndRemainder (D : ℕ) :
    FullSpace D ≃ₗ[ℝ] ℝ × CoefficientSpace D where
  toFun P := (coeff 0 P.val, (coefficientPolynomialEquiv D).symm (discardConstant D P))
  map_add' P Q := by simp [map_add]
  map_smul' a P := by simp [map_smul]
  invFun z := ⟨C z.1 + coefficientPolynomial z.2,
    (MvPolynomial.mem_restrictTotalDegree (Fin 3) D _).mpr
      ((totalDegree_add _ _).trans (max_le (by simp) (coefficientPolynomial_totalDegree z.2)))⟩
  left_inv P := by
    apply Subtype.ext
    change C (coeff 0 P.val) + (coefficientPolynomialEquiv D
      ((coefficientPolynomialEquiv D).symm (discardConstant D P))).val = _
    rw [LinearEquiv.apply_symm_apply,discardConstant_eq]
    ring
  right_inv z := by
    obtain ⟨a,F⟩ := z
    apply Prod.ext
    · change coeff 0 (C a + coefficientPolynomial F) = a
      simp [coefficientPolynomial_constantCoeff]
    · apply (coefficientPolynomialEquiv D).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [discardConstant_eq]
      change (C a + coefficientPolynomial F) - C (coeff 0 (C a + coefficientPolynomial F)) =
        coefficientPolynomial F
      rw [coeff_add,coeff_zero_C,coefficientPolynomial_constantCoeff,add_zero]
      ring

private theorem affineMap_0_preserves_const (B : Matrix (Fin 3) (Fin 3) ℝ) (P : TriPoly) :
    coeff 0 (affinePolynomialMap 0 B P) = coeff 0 P := by
  have h := eval_affinePolynomialMap 0 B P (0 : PhysicalSpace)
  have h0 : affinePoint 0 B (0 : PhysicalSpace) = 0 := by
    ext i
    simp [affinePoint]
  rw [h0] at h
  change constantCoeff (affinePolynomialMap 0 B P) = constantCoeff P
  simpa only [MvPolynomial.eval_zero] using h

private theorem affineBoundedMap_constAndRemainder (D : ℕ) (M : Tangent →L[ℝ] Tangent) :
    ((constAndRemainder D : FullSpace D →ₗ[ℝ] ℝ × CoefficientSpace D) ∘ₗ
        affineBoundedMap D 0 (physicalLinearMatrix M) ∘ₗ
        ((constAndRemainder D).symm : ℝ × CoefficientSpace D →ₗ[ℝ] FullSpace D)) =
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (affineCoefficientMap D 0 (physicalLinearMatrix M)) := by
  let B := physicalLinearMatrix M
  apply LinearMap.ext
  intro P
  obtain ⟨a,F⟩ := P
  apply Prod.ext
  · change coeff 0 (affinePolynomialMap 0 B (C a + coefficientPolynomial F)) = a
    rw [affineMap_0_preserves_const,coeff_add,coeff_zero_C,coefficientPolynomial_constantCoeff,add_zero]
  · apply (coefficientPolynomialEquiv D).injective
    apply Subtype.ext
    change (coefficientPolynomialEquiv D ((coefficientPolynomialEquiv D).symm
      (discardConstant D (affineBoundedMap D 0 B ((constAndRemainder D).symm (a,F)))))).val =
      coefficientPolynomial (affineCoefficientMap D 0 B F)
    rw [LinearEquiv.apply_symm_apply,discardConstant_eq,polynomial_affineCoefficientMap,phase_zero,
      map_zero,sub_zero]
    change affinePolynomialMap 0 B (C a + coefficientPolynomial F) -
      C (coeff 0 (affinePolynomialMap 0 B (C a + coefficientPolynomial F))) = _
    rw [affineMap_0_preserves_const,coeff_add,coeff_zero_C,coefficientPolynomial_constantCoeff,
      add_zero,map_add]
    have hC : affinePolynomialMap 0 B (C a) = C a := by
      exact aeval_C _ a
    rw [hC]
    ring

theorem fullAffineMap_det (D : ℕ) (M : Tangent →L[ℝ] Tangent) :
    LinearMap.det (fullAffineMap D M) = (tangentialMatrix M).det ^ chi D := by
  change LinearMap.det ((fullCoefficientEquiv D : FullSpace D →ₗ[ℝ] FullCoefficients D) ∘ₗ
    affineBoundedMap D 0 (physicalLinearMatrix M) ∘ₗ _) = _
  rw [LinearMap.det_conj,← LinearMap.det_conj
    (affineBoundedMap D 0 (physicalLinearMatrix M)) (constAndRemainder D),
    affineBoundedMap_constAndRemainder,LinearMap.det_prodMap,LinearMap.det_id,one_mul,
    affineCoefficientMap_centered_det,physicalLinearMatrix_det]

end PaperI.StrongAtlas

namespace PaperI.StrongAtlas

open MvPolynomial Matrix
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex)

private def restrictionCoefficients (D : ℕ) (w : Bool) (q : Fin 3 → BiPoly) :
    FullCoefficients D →ₗ[ℝ] (SelectedRow w D → ℝ) where
  toFun F row := coeff (exponentOf row) (substitutedRestriction D q row.val.1 F)
  map_add' P Q := by
    ext r
    simp [substitutedRestriction,IteratedNormalFiltrationBasis.fullPolynomial,
      NormalFiltrationAction.normalDerivative_add,map_add,MvPolynomial.coeff_add]
  map_smul' a P := by
    ext r
    change coeff (exponentOf r) (aeval q (NormalFiltrationAction.normalDerivative r.val.1
        (IteratedNormalFiltrationBasis.fullPolynomial D (a • P)).val)) =
      a * coeff (exponentOf r) (aeval q (NormalFiltrationAction.normalDerivative r.val.1
        (IteratedNormalFiltrationBasis.fullPolynomial D P).val))
    rw [IteratedNormalFiltrationBasis.fullPolynomial, map_smul,Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul,NormalFiltrationAction.normalDerivative_C_mul,
      map_mul,aeval_C,algebraMap_eq,coeff_C_mul]
    rfl

def physicalComposeCoordinates (M : Tangent →L[ℝ] Tangent) (q : Fin 3 → BiPoly) :
    Fin 3 → BiPoly := fun a => aeval q (affineCoordinate 0 (physicalLinearMatrix M) a)

private theorem restrictionCoefficients_physicalCompose (D : ℕ) (w : Bool)
    (M : Tangent →L[ℝ] Tangent) (q : Fin 3 → BiPoly) :
    restrictionCoefficients D w (physicalComposeCoordinates M q) =
      (restrictionCoefficients D w q).comp (fullAffineMap D M) := by
  apply LinearMap.ext
  intro F
  funext row
  change coeff (exponentOf row)
      (aeval (fun a => aeval q (affineCoordinate 0 (physicalLinearMatrix M) a))
        (NormalFiltrationAction.normalDerivative row.val.1
          (IteratedNormalFiltrationBasis.fullPolynomial D F).val)) =
    coeff (exponentOf row)
      (aeval q (NormalFiltrationAction.normalDerivative row.val.1
        (IteratedNormalFiltrationBasis.fullPolynomial D (fullAffineMap D M F)).val))
  rw [fullAffineMap_polynomial,normalDerivative_affine_commute,affinePolynomialMap]
  rw [MvPolynomial.comp_aeval_apply (f := affineCoordinate 0 (physicalLinearMatrix M))
    (aeval q : TriPoly →ₐ[ℝ] BiPoly)]

theorem restrictionDet_physicalCompose (D : ℕ) (w : Bool)
    (e : SelectedRow w D ≃ FullIndex D) (M : Tangent →L[ℝ] Tangent) (q : Fin 3 → BiPoly) :
    atlasDet e (substitutedRestrictionMatrix D w (physicalComposeCoordinates M q)) =
      atlasDet e (substitutedRestrictionMatrix D w q) *
        (tangentialMatrix M).det ^ chi D := by
  classical
  let C := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hm (v : Fin 3 → BiPoly) : LinearMap.toMatrix'
        ((restrictionCoefficients D w v).comp C.toLinearMap) =
      (substitutedRestrictionMatrix D w v).submatrix id e := by
    ext r c
    rw [LinearMap.toMatrix'_apply]
    have hc : (fun j : SelectedRow w D => if j=c then (1:ℝ) else 0) =
        (Pi.single c 1 : SelectedRow w D → ℝ) := by
      funext j
      simp [Pi.single_apply]
    rw [hc]
    have hC : C (Pi.single c 1) = Pi.single (e c) 1 := by
      ext k
      change (Pi.single c 1 : SelectedRow w D → ℝ) (e.symm k) =
        (Pi.single (e c) 1 : FullIndex D → ℝ) k
      simp [Pi.single_apply,e.symm_apply_eq]
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,hC]
    rfl
  have hE : ((restrictionCoefficients D w (physicalComposeCoordinates M q)).comp C.toLinearMap) =
      ((restrictionCoefficients D w q).comp C.toLinearMap).comp
        (C.symm.toLinearMap ∘ₗ (fullAffineMap D M) ∘ₗ C.toLinearMap) := by
    rw [restrictionCoefficients_physicalCompose]
    ext v row
    simp [LinearMap.comp_apply]
  simp only [atlasDet,← hm,LinearMap.det_toMatrix',hE,LinearMap.det_comp]
  have hc := LinearMap.det_conj (fullAffineMap D M) C.symm
  rw [LinearEquiv.symm_symm,fullAffineMap_det] at hc
  rw [hc]

end PaperI.StrongAtlas

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

private theorem tangentTaylorPolynomial_add (N : ℕ) (f g : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (hg : ContDiffAt ℝ (N : WithTop ℕ∞) g 0) :
    tangentTaylorPolynomial N (fun u => f u+g u) =
      tangentTaylorPolynomial N f + tangentTaylorPolynomial N g := by
  ext e
  rw [coeff_add]
  by_cases he : e.degree ≤ N
  · rw [← rowExponent_expand e]
    have hdeg : e.degree = e 0 + e 1 := by
      rw [Finsupp.degree_eq_weight_one,← rowExponent_expand e,weight_rowExponent]
      simp [rowExponent_coordinates]
    have hle : e 0+e 1 ≤ N := hdeg ▸ he
    rw [coeff_tangentTaylorPolynomial _ _ (hf.add hg) _ _ hle,
      coeff_tangentTaylorPolynomial _ _ hf _ _ hle,coeff_tangentTaylorPolynomial _ _ hg _ _ hle]
    have ht : ((e 0+e 1 : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hle
    simp only [spatialTaylorCoeff,iteratedFDeriv_add_apply' (hf.of_le ht) (hg.of_le ht),
      ContinuousMultilinearMap.add_apply,mul_add]
  · have hzero (k : Tangent → ℝ) : coeff e (tangentTaylorPolynomial N k) = 0 :=
      coeff_eq_zero_of_totalDegree_lt ((totalDegree_tangentTaylorPolynomial_le N k).trans_lt (lt_of_not_ge he))
    rw [hzero,hzero,hzero,add_zero]

private theorem tangentTaylorPolynomial_smul (N : ℕ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) (b : ℝ) :
    tangentTaylorPolynomial N (fun u => b*f u) = C b * tangentTaylorPolynomial N f := by
  ext e
  rw [coeff_C_mul]
  by_cases he : e.degree ≤ N
  · rw [← rowExponent_expand e]
    have hdeg : e.degree = e 0 + e 1 := by
      rw [Finsupp.degree_eq_weight_one,← rowExponent_expand e,weight_rowExponent]
      simp [rowExponent_coordinates]
    have hle : e 0+e 1 ≤ N := hdeg ▸ he
    have hbf : ContDiffAt ℝ (N : WithTop ℕ∞) (fun u => b*f u) 0 := hf.const_smul b
    rw [coeff_tangentTaylorPolynomial _ _ hbf _ _ hle,
      coeff_tangentTaylorPolynomial _ _ hf _ _ hle]
    have ht : ((e 0+e 1 : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hle
    have hb : (fun u => b*f u) = b • f := rfl
    rw [spatialTaylorCoeff,spatialTaylorCoeff,hb,iteratedFDeriv_const_smul_apply (hf.of_le ht)]
    simp only [ContinuousMultilinearMap.smul_apply,smul_eq_mul]
    ring
  · have hzero (k : Tangent → ℝ) : coeff e (tangentTaylorPolynomial N k) = 0 :=
      coeff_eq_zero_of_totalDegree_lt ((totalDegree_tangentTaylorPolynomial_le N k).trans_lt (lt_of_not_ge he))
    rw [hzero,hzero,mul_zero]

theorem tangentTaylor_physicalCompose (N : ℕ) (M : Tangent →L[ℝ] Tangent)
    (g : Tangent → ℝ) (z : Tangent → Tangent)
    (hz : ContDiffAt ℝ (N : WithTop ℕ∞) z 0) :
    let Q := fun a : Fin 3 => tangentTaylorPolynomial N
      (fun u => (![g u,z u 0,z u 1] : Fin 3 → ℝ) a)
    physicalComposeCoordinates M Q =
      fun a : Fin 3 => tangentTaylorPolynomial N
        (fun u => (![g u,(M (z u)) 0,(M (z u)) 1] : Fin 3 → ℝ) a) := by
  dsimp only
  have h0 := (contDiffAt_pi.mp hz) 0
  have h1 := (contDiffAt_pi.mp hz) 1
  have hd (i : Fin 2) : (fun u => M (z u) i) = fun u =>
      tangentialMatrix M i 0 * z u 0 + tangentialMatrix M i 1 * z u 1 := by
    funext u
    have h := congrArg (fun v : Tangent => v i) (tangentialMatrix_mulVec M (z u))
    simp only [Matrix.mulVec, dotProduct,Fin.sum_univ_two] at h
    exact h.symm
  have hlin (i : Fin 2) : tangentTaylorPolynomial N (fun u => M (z u) i) =
      C (tangentialMatrix M i 0) * tangentTaylorPolynomial N (fun u => z u 0) +
      C (tangentialMatrix M i 1) * tangentTaylorPolynomial N (fun u => z u 1) := by
    have ha : ContDiffAt ℝ (N : WithTop ℕ∞) (fun u => tangentialMatrix M i 0 * z u 0) 0 :=
      (contDiffAt_const : ContDiffAt ℝ (N : WithTop ℕ∞)
        (fun _ : Tangent => tangentialMatrix M i 0) 0).mul h0
    have hb : ContDiffAt ℝ (N : WithTop ℕ∞) (fun u => tangentialMatrix M i 1 * z u 1) 0 :=
      (contDiffAt_const : ContDiffAt ℝ (N : WithTop ℕ∞)
        (fun _ : Tangent => tangentialMatrix M i 1) 0).mul h1
    rw [hd, tangentTaylorPolynomial_add N _ _ ha hb,
      tangentTaylorPolynomial_smul N _ h0, tangentTaylorPolynomial_smul N _ h1]
  funext a
  fin_cases a
  · simp [physicalComposeCoordinates,affineCoordinate,physicalLinearMatrix,Fin.sum_univ_succ]
  · simpa [physicalComposeCoordinates,affineCoordinate,physicalLinearMatrix,
      Fin.sum_univ_succ,algebraMap_eq] using (hlin 0).symm
  · simpa [physicalComposeCoordinates,affineCoordinate,physicalLinearMatrix,
      Fin.sum_univ_succ,algebraMap_eq] using (hlin 1).symm

end PaperI.StrongAtlas
