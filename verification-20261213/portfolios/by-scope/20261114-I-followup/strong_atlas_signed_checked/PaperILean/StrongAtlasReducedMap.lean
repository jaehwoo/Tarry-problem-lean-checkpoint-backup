import PaperILean.StrongAtlasMovingDeterminant
import PaperILean.StrongAtlasFixedQuotient

noncomputable section

namespace PaperI.StrongAtlas

open Filter Matrix
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra

abbrev RetainedRows (w : Bool) (D : ℕ) :=
  Complement (SelectedRow w D) (constantRow w D)

def retainedActualOutput (D : ℕ) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (r : RetainedRows w D) : ℝ :=
  actualOutput D w ψ Γ (zeroInsert (zeroIndex D) a) r.val

def zeroInsertContinuous (D : ℕ) : NonconstantCoefficients D →L[ℝ] FullCoefficients D := by
  classical
  exact ContinuousLinearMap.pi (fun c => if h : c = zeroIndex D then 0
    else ContinuousLinearMap.proj ⟨c,h⟩)

theorem zeroInsertContinuous_apply (D : ℕ) (a : NonconstantCoefficients D) :
    zeroInsertContinuous D a = zeroInsert (zeroIndex D) a := by
  classical
  ext c
  by_cases hc : c = zeroIndex D
  · subst c
    simp [zeroInsertContinuous,zeroInsert_at]
  · simp [zeroInsertContinuous,zeroInsert_complement,zeroInsert, hc]

def keepOutputContinuous (D : ℕ) (w : Bool) :
    (SelectedRow w D → ℝ) →L[ℝ] (RetainedRows w D → ℝ) :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj r.val

theorem retainedActualOutput_fderiv (D : ℕ) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (h : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) (zeroInsert (zeroIndex D) a)) :
    HasFDerivAt (retainedActualOutput D w ψ Γ)
      (((keepOutputContinuous D w).comp
        (fderiv ℝ (actualOutput D w ψ Γ) (zeroInsert (zeroIndex D) a))).comp
        (zeroInsertContinuous D)) a := by
  have hI : HasFDerivAt (fun x => zeroInsert (zeroIndex D) x) (zeroInsertContinuous D) a := by
    have he : (zeroInsertContinuous D : NonconstantCoefficients D → FullCoefficients D) =
        (fun x => zeroInsert (zeroIndex D) x) := funext (zeroInsertContinuous_apply D)
    rw [← he]
    exact (zeroInsertContinuous D).hasFDerivAt
  exact (keepOutputContinuous D w).hasFDerivAt.comp a
    ((h.differentiableAt le_rfl).hasFDerivAt.comp a hI)

theorem actualOutput_constant_column_fderiv (D : ℕ) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D)
    (h : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) F) :
    (fderiv ℝ (actualOutput D w ψ Γ) F) (Pi.single (zeroIndex D) (1 : ℝ)) =
      Pi.single (constantRow w D) (1 : ℝ) := by
  let u : FullCoefficients D := Pi.single (zeroIndex D) 1
  have hL : HasDerivAt (fun t : ℝ => F+t • u) u 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add F)
  have hJ := (h.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  exact hJ.deriv.symm.trans (actualOutput_axis_hasDerivAt D w ψ Γ F).deriv

def constantCompatibleGauge (D : ℕ) (hD : 6 ≤ D) (w : Bool) :
    SelectedRow w D ≃ IteratedNormalFiltrationBasis.FullIndex D :=
  let ec := outputComplementEquiv w D hD
  (Equiv.sumCompl (fun r : SelectedRow w D => r = constantRow w D)).symm.trans
    ((Equiv.sumCongr (Equiv.ofUnique _ _) ec.symm).trans
      (Equiv.sumCompl (fun c : IteratedNormalFiltrationBasis.FullIndex D => c = zeroIndex D)))

theorem constantCompatibleGauge_normal (D : ℕ) (hD : 6 ≤ D) (w : Bool) :
    constantCompatibleGauge D hD w (constantRow w D) = zeroIndex D := by
  classical
  unfold constantCompatibleGauge
  rw [Equiv.trans_apply,Equiv.sumCompl_apply_symm_of_pos
    (fun r : SelectedRow w D => r = constantRow w D) (constantRow w D) rfl]
  rfl

theorem constantCompatibleGauge_retained (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (r : RetainedRows w D) :
    constantCompatibleGauge D hD w r.val = ((outputComplementEquiv w D hD).symm r).val := by
  classical
  unfold constantCompatibleGauge
  rw [Equiv.trans_apply,Equiv.sumCompl_apply_symm_of_neg
    (fun s : SelectedRow w D => s = constantRow w D) r.val r.property]
  rfl

/-- The determinant of the literal retained map agrees with the full
coefficient determinant after deleting the sole unit column. -/
theorem retainedActualOutput_det (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (h : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) (zeroInsert (zeroIndex D) a)) :
    let F := zeroInsert (zeroIndex D) a
    let L := (fderiv ℝ (retainedActualOutput D w ψ Γ) a).toLinearMap
    let eo := outputComplementEquiv w D hD
    atlasDet (constantCompatibleGauge D hD w) (movingJacobianMatrix D w Γ ψ F) =
      ((LinearMap.toMatrix' L).submatrix eo id).det := by
  classical
  let F := zeroInsert (zeroIndex D) a
  let J := (fderiv ℝ (actualOutput D w ψ Γ) F).toLinearMap
  let e := constantCompatibleGauge D hD w
  let er := outputComplementEquiv w D hD
  let eo : Unit ⊕ RetainedRows w D ≃ SelectedRow w D :=
    (Equiv.sumCongr (Equiv.ofUnique _ _) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun r : SelectedRow w D => r = constantRow w D))
  have heu : eo (.inl ()) = constantRow w D := rfl
  have her (r : RetainedRows w D) : eo (.inr r) = r.val := rfl
  have hJ := actualOutput_constant_column_fderiv D w ψ Γ F h
  have hMat : ((movingJacobianMatrix D w Γ ψ F).submatrix id e).submatrix eo eo =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
        (fun _ s => J (Pi.single ((er.symm s).val) 1) (constantRow w D)) 0
        (fun r s : RetainedRows w D => J (Pi.single ((er.symm s).val) 1) r.val) := by
    ext a b
    cases a with
    | inl a => cases a; cases b with
      | inl b =>
        cases b
        change J (Pi.single (e (eo (.inl ()))) 1) (eo (.inl ())) = 1
        rw [heu,constantCompatibleGauge_normal]
        exact congrFun hJ (constantRow w D) |>.trans (Pi.single_eq_same ..)
      | inr b =>
        change J (Pi.single (e (eo (.inr b))) 1) (eo (.inl ())) = _
        rw [heu,her,constantCompatibleGauge_retained]
        rfl
    | inr a => cases b with
      | inl b =>
        cases b
        change J (Pi.single (e (eo (.inl ()))) 1) (eo (.inr a)) = 0
        rw [heu,her,constantCompatibleGauge_normal]
        simpa only [Pi.single_eq_of_ne a.property] using congrFun hJ a.val
      | inr b =>
        change J (Pi.single (e (eo (.inr b))) 1) (eo (.inr a)) = _
        rw [her,her,constantCompatibleGauge_retained]
        rfl
  have hM := congrArg Matrix.det hMat
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hM
  change ((movingJacobianMatrix D w Γ ψ F).submatrix id e).det = _
  rw [hM]
  let L := (fderiv ℝ (retainedActualOutput D w ψ Γ) a).toLinearMap
  have hDerv := (retainedActualOutput_fderiv D w ψ Γ a h).fderiv
  have hReduced : (LinearMap.toMatrix' L).submatrix er id =
      (fun r s : NonconstantIndex D => J (Pi.single s.val 1) (er r).val) := by
    ext r s
    rw [Matrix.submatrix_apply,LinearMap.toMatrix'_apply]
    have he : (fun k : NonconstantIndex D => if k=id s then (1:ℝ) else 0) = Pi.single s 1 := by
      funext k
      simp [Pi.single_apply]
    rw [he]
    change L (Pi.single s 1) (er r) = _
    rw [show L = _ from congrArg ContinuousLinearMap.toLinearMap hDerv]
    change J (zeroInsertContinuous D (Pi.single s 1)) (er r).val = _
    rw [zeroInsertContinuous_apply,zeroInsert_single]
  rw [hReduced]
  let A : Matrix (RetainedRows w D) (RetainedRows w D) ℝ :=
    fun r s => J (Pi.single ((er.symm s).val) 1) r.val
  have hA : A.submatrix er er =
      (fun r s : NonconstantIndex D => J (Pi.single s.val 1) (er r).val) := by
    ext r s
    simp [A]
  rw [← hA,Matrix.det_submatrix_equiv_self]

end PaperI.StrongAtlas
