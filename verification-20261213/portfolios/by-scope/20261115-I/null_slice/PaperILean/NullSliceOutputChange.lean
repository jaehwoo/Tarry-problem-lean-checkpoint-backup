import PaperILean.NullSliceLiteralRows
import PaperILean.NullSliceActualPointFactor
import PaperILean.ParentLiftWhole

/-! Extend the fixed graph-row operation by the identity on all scalar
output rows. Move the four physical graph entries to the same labeled axes
as the four monomial constraints before taking the square restriction. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Set Matrix OrderMIncidence OrderMSlice
open scoped Topology Matrix
open StrongAtlasActualConstantColumn (Tangent)
open StrongAtlas

abbrev OffGraphRows {I J : Type} (j : J ↪ I) := {i : I // i ∉ Set.range j}

def graphOutputIndices {I J : Type} (j : J ↪ I) : J ⊕ OffGraphRows j ≃ I := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range j))

def graphOutputSplit {I J : Type} [Fintype I] [Fintype J] (j : J ↪ I) :
    (I → ℝ) ≃L[ℝ] (J → ℝ) × (OffGraphRows j → ℝ) := by
  classical
  exact (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (graphOutputIndices j)).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ))

@[simp] theorem graphOutputSplit_graph {I J : Type} [Fintype I] [Fintype J] (j : J ↪ I)
    (Y : I → ℝ) (a : J) :
    (graphOutputSplit j Y).1 a = Y (j a) := by
  classical
  rfl

@[simp] theorem graphOutputSplit_scalar {I J : Type} [Fintype I] [Fintype J] (j : J ↪ I)
    (Y : I → ℝ) (a : OffGraphRows j) :
    (graphOutputSplit j Y).2 a = Y a.val := by
  classical
  rfl

def changeGraphOutput {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (j : J ↪ I) (A : Matrix J J ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) := by
  classical
  let E := graphOutputSplit j
  let T := A.toLin'.toContinuousLinearMap
  exact E.symm.toContinuousLinearMap.comp
    ((T.prodMap (ContinuousLinearMap.id ℝ (OffGraphRows j → ℝ))).comp E.toContinuousLinearMap)

theorem changeGraphOutput_det {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (j : J ↪ I) (A : Matrix J J ℝ) : (changeGraphOutput j A).det = A.det := by
  classical
  let E := graphOutputSplit j
  let T := A.toLin'.toContinuousLinearMap
  let L := T.prodMap (ContinuousLinearMap.id ℝ (OffGraphRows j → ℝ))
  change LinearMap.det (E.symm.toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap ∘ₗ E.toLinearEquiv.toLinearMap) = _
  refine (LinearMap.det_conj L.toLinearMap E.symm.toLinearEquiv).trans ?_
  change LinearMap.det (A.toLin'.prodMap (LinearMap.id : (OffGraphRows j → ℝ) →ₗ[ℝ] _)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_toLin', LinearMap.det_id,mul_one]

@[simp] theorem changeGraphOutput_readGraph {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (j : J ↪ I) (A : Matrix J J ℝ) (Y : I → ℝ) (a : J) :
    changeGraphOutput j A Y (j a) = (A *ᵥ (fun g => Y (j g))) a := by
  classical
  rw [← graphOutputSplit_graph j (changeGraphOutput j A Y) a]
  change (graphOutputSplit j ((graphOutputSplit j).symm
    (A *ᵥ (graphOutputSplit j Y).1,(graphOutputSplit j Y).2))).1 a = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem changeGraphOutput_readScalar {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (j : J ↪ I) (A : Matrix J J ℝ) (Y : I → ℝ) (a : OffGraphRows j) :
    changeGraphOutput j A Y a.val = Y a.val := by
  classical
  rw [← graphOutputSplit_scalar j (changeGraphOutput j A Y) a]
  change (graphOutputSplit j ((graphOutputSplit j).symm
    (A *ᵥ (graphOutputSplit j Y).1,(graphOutputSplit j Y).2))).2 a = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

def rowPlacement {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k) : Equiv.Perm (MonomialIndex k) :=
  (coefficientIndices r).symm.trans
    ((Equiv.sumCongr (Fintype.equivOfCardEq ((card_freeIndex r).trans (card_freeIndex s).symm))
      (Equiv.refl _)).trans (coefficientIndices s))

@[simp] theorem rowPlacement_normal {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k) (i : Fin 4) :
    rowPlacement r s (r i) = s i := by
  have h : (coefficientIndices r).symm (r i) = Sum.inr i := by
    rw [← coefficientIndices_normal r i,Equiv.symm_apply_apply]
  simp only [rowPlacement,Equiv.trans_apply,h,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.refl_apply,coefficientIndices_normal]

def reorderOutput {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k) :
    CoefficientSpace k ≃L[ℝ] CoefficientSpace k :=
  (LinearEquiv.funCongrLeft ℝ ℝ (rowPlacement r s)).toContinuousLinearEquiv

@[simp] theorem reorderOutput_readNormal {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k)
    (Y : CoefficientSpace k) (i : Fin 4) :
    (splitCoefficients r (reorderOutput r s Y)).2 i = Y (s i) := by
  rw [splitCoefficients_normal]
  change Y (rowPlacement r s (r i)) = _
  rw [rowPlacement_normal]

theorem reorderOutput_abs_det {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k) :
    |(reorderOutput r s).toContinuousLinearMap.det| = 1 := by
  classical
  let e := rowPlacement r s
  have hMat : LinearMap.toMatrix' (reorderOutput r s).toLinearEquiv.toLinearMap =
      (1 : Matrix (MonomialIndex k) (MonomialIndex k) ℝ).submatrix e (Equiv.refl _) := by
    ext i j
    rw [LinearMap.toMatrix'_apply,Matrix.submatrix_apply]
    change (if e i = j then (1 : ℝ) else 0) = _
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  change |LinearMap.det (reorderOutput r s).toLinearEquiv.toLinearMap| = 1
  rw [← LinearMap.det_toMatrix',hMat,Matrix.abs_det_submatrix_equiv_equiv,Matrix.det_one,abs_one]

/-- A fixed output coordinate change has the full atlas's absolute
Jacobian on the explicitly split input and output axes. -/
theorem split_output_abs_det {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (P : CoefficientSpace k →L[ℝ] CoefficientSpace k) (hP : |P.det| = 1)
    (F : CoefficientSpace k → CoefficientSpace k) (u : FreeCoordinates r)
    (h : DifferentiableAt ℝ F (zeroNormal r u)) :
    |(fderiv ℝ (splitCoefficients r ∘ P ∘ F ∘ (splitCoefficients r).symm) (u,0)).det| =
      |(fderiv ℝ F (zeroNormal r u)).det| := by
  let E := splitCoefficients r
  let D := fderiv ℝ F (zeroNormal r u)
  have ha := h.hasFDerivAt.comp (u,0) (E.symm.toContinuousLinearMap.hasFDerivAt)
  have hb := E.toContinuousLinearMap.hasFDerivAt.comp (u,0) (P.hasFDerivAt.comp (u,0) ha)
  have hC : fderiv ℝ (splitCoefficients r ∘ P ∘ F ∘ (splitCoefficients r).symm) (u,0) =
      E.toContinuousLinearMap.comp ((P.comp D).comp E.symm.toContinuousLinearMap) := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact hb.fderiv
  rw [hC]
  change |LinearMap.det (E.toLinearEquiv.toLinearMap ∘ₗ (P.toLinearMap.comp D.toLinearMap) ∘ₗ E.symm.toLinearEquiv.toLinearMap)| =
    |LinearMap.det D.toLinearMap|
  have h₁ := congrArg abs (LinearMap.det_conj (P.toLinearMap.comp D.toLinearMap) E.toLinearEquiv)
  refine h₁.trans ?_
  rw [LinearMap.det_comp,abs_mul]
  change |P.det| * |D.det| = |D.det|
  rw [hP,one_mul]

end PaperI.NullSlice
