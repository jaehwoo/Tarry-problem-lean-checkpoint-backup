import PaperILean.ParentLiftBridge

noncomputable section

namespace PaperI.ParentLift

open Matrix Set Filter
open scoped Topology
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DifferentiationCoefficientChange (GIndex)
open DerivativeAtlasGraphParameter (GSpace)
open DerivativeAtlasClosure (coordinateJacobian)

attribute [local irreducible] actualOutput graphSection normalValue

def fullRowReindex (D : ℕ) (hD : 6≤D) (w : Bool) :
    (SelectedRow w D → ℝ) ≃L[ℝ] FullCoefficients D :=
  (LinearEquiv.funCongrLeft ℝ ℝ (constantCompatibleGauge D hD w).symm).toContinuousLinearEquiv

def squareFullOutput (D : ℕ) (hD : 6≤D) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) : FullCoefficients D → FullCoefficients D :=
  fullRowReindex D hD w ∘ actualOutput D w ψ Γ

theorem coordinateJacobian_eq_toMatrix {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → (I → ℝ)) (a : I → ℝ) (hf : DifferentiableAt ℝ f a) :
    coordinateJacobian f a = LinearMap.toMatrix' (fderiv ℝ f a).toLinearMap := by
  ext i j
  have h := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp a hf.hasFDerivAt
  change HasFDerivAt (fun x => f x i) _ a at h
  change fderiv ℝ (fun x => f x i) a (Pi.single j 1) = _
  rw [h.fderiv, LinearMap.toMatrix'_apply]
  exact congrArg (fun z : I → ℝ => fderiv ℝ f a z i)
    (by ext k; simp [Pi.single_apply])

theorem coordinateJacobian_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (f : (I → ℝ) → (I → ℝ)) (a : J → ℝ)
    (h : DifferentiableAt ℝ f (a ∘ e)) :
    (coordinateJacobian (fun (x : J → ℝ) j => f (x ∘ e) (e.symm j)) a).det =
      (coordinateJacobian f (a ∘ e)).det := by
  let E := (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv
  have hlin (j : J) :
      (E : (J → ℝ) →L[ℝ] (I → ℝ)) (Pi.single j 1) = Pi.single (e.symm j) 1 := by
    ext i
    change (Pi.single j (1:ℝ) : J → ℝ) (e i) = (Pi.single (e.symm j) (1:ℝ) : I → ℝ) i
    simp only [Pi.single_apply]
    by_cases hij : e i = j
    · simp [hij, show i = e.symm j from (e.eq_symm_apply).2 hij]
    · simp [hij, show i ≠ e.symm j from fun h' => hij ((e.eq_symm_apply).1 h')]
  have he : coordinateJacobian (fun (x : J → ℝ) j => f (x ∘ e) (e.symm j)) a =
      (coordinateJacobian f (a ∘ e)).submatrix e.symm e.symm := by
    ext i j
    have hfi := (differentiableAt_apply (e.symm i) _).comp _ h
    have hd := hfi.hasFDerivAt.comp a (E : (J → ℝ) →L[ℝ] (I → ℝ)).hasFDerivAt
    change HasFDerivAt (fun x => f (x ∘ e) (e.symm i)) _ a at hd
    change fderiv ℝ (fun x => f (x ∘ e) (e.symm i)) a (Pi.single j 1) = _
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hlin]
    rfl
  rw [he, Matrix.det_submatrix_equiv_self]

private theorem full_zeroInsert_decompose (D : ℕ) (F : FullCoefficients D) :
    zeroInsert (zeroIndex D) (dropConstant D F) +
      F (zeroIndex D) • (Pi.single (zeroIndex D) (1 : ℝ) : FullCoefficients D) = F := by
  classical
  ext e
  by_cases h : e = zeroIndex D
  · subst e
    simp [StrongAtlasFixedQuotientAlgebra.zeroInsert_at]
  · have hv := StrongAtlasFixedQuotientAlgebra.zeroInsert_complement (zeroIndex D)
      (dropConstant D F) ⟨e,h⟩
    change zeroInsert (zeroIndex D) (dropConstant D F) e = F e at hv
    simp [hv,Pi.single_eq_of_ne h]

theorem fullOutput_same_fderiv_at_zeroConstant (D : ℕ) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D) :
    fderiv ℝ (actualOutput D w ψ Γ) F =
      fderiv ℝ (actualOutput D w ψ Γ) (zeroInsert (zeroIndex D) (dropConstant D F)) := by
  classical
  let P := zeroInsert (zeroIndex D) (dropConstant D F)
  let s : FullCoefficients D := F (zeroIndex D) • (Pi.single (zeroIndex D) 1 : FullCoefficients D)
  let u : SelectedRow w D → ℝ := F (zeroIndex D) •
    (Pi.single (StrongAtlasFixedQuotient.constantRow w D) 1 : SelectedRow w D → ℝ)
  have he : (fun a : FullCoefficients D => actualOutput D w ψ Γ (a+s)) =
      fun a => actualOutput D w ψ Γ a + u := by
    funext a
    exact actualOutput_add_axis D w ψ Γ a (F (zeroIndex D))
  have h : fderiv ℝ (fun a => actualOutput D w ψ Γ (a+s)) P =
      fderiv ℝ (fun a => actualOutput D w ψ Γ a + u) P := congrArg (fun g => fderiv ℝ g P) he
  rw [fderiv_comp_add_right, fderiv_add_const] at h
  rw [show P+s = F from full_zeroInsert_decompose D F] at h
  exact h

theorem squareFullOutput_det (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D)
    (hF : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) F)
    (h0 : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) (zeroInsert (zeroIndex D) (dropConstant D F))) :
    (coordinateJacobian (squareFullOutput D hD w ψ Γ) F).det =
      actualRetainedJacobian D hD w ψ Γ (dropConstant D F) := by
  classical
  let L := fullRowReindex D hD w
  have hC : HasFDerivAt (fun G => L (actualOutput D w ψ Γ G))
      ((L : (SelectedRow w D → ℝ) →L[ℝ] FullCoefficients D).comp (fderiv ℝ (actualOutput D w ψ Γ) F)) F :=
    (L : (SelectedRow w D → ℝ) →L[ℝ] FullCoefficients D).hasFDerivAt.comp F
      (hF.differentiableAt le_rfl).hasFDerivAt
  change (coordinateJacobian (fun G => L (actualOutput D w ψ Γ G)) F).det = _
  rw [coordinateJacobian_eq_toMatrix _ _ hC.differentiableAt]
  rw [hC.fderiv, fullOutput_same_fderiv_at_zeroConstant]
  let gauge := constantCompatibleGauge D hD w
  let P := zeroInsert (zeroIndex D) (dropConstant D F)
  have he := retainedActualOutput_det D hD w ψ Γ (dropConstant D F) h0
  change atlasDet gauge (movingJacobianMatrix D w Γ ψ P) =
    actualRetainedJacobian D hD w ψ Γ (dropConstant D F) at he
  rw [← he]
  let A := LinearMap.toMatrix'
    ((L : (SelectedRow w D → ℝ) →L[ℝ] FullCoefficients D).comp
      (fderiv ℝ (actualOutput D w ψ Γ) P)).toLinearMap
  have hm : A.submatrix gauge gauge = (movingJacobianMatrix D w Γ ψ P).submatrix id gauge := by
    ext i j
    dsimp only [A]
    rw [Matrix.submatrix_apply, LinearMap.toMatrix'_apply]
    rw [show (fun k : FullIndex D => if k = gauge j then (1:ℝ) else 0) = Pi.single (gauge j) 1 by
      ext k; simp [Pi.single_apply]]
    change ((fderiv ℝ (actualOutput D w ψ Γ) P) (Pi.single (gauge j) 1)) (gauge.symm (gauge i)) = _
    rw [gauge.symm_apply_apply]
    rfl
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self gauge A, hm]
  rfl

def derivativeAtlas (k r : ℕ) (hrk : r≤k) (hD : 6≤k-r) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters (k-r) → ℝ) (G : GSpace k r) : GSpace k r :=
  (derivativeCoeffEquiv k r hrk).symm
    (squareFullOutput (k-r) hD w ψ Γ (derivativeCoeffEquiv k r hrk G))

theorem derivativeAtlas_det (k r : ℕ) (hrk : r≤k) (hD : 6≤k-r) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters (k-r) → ℝ)
    (G : GSpace k r)
    (hF : ContDiffAt ℝ 1 (actualOutput (k-r) w ψ Γ) (derivativeCoeffEquiv k r hrk G))
    (h0 : ContDiffAt ℝ 1 (actualOutput (k-r) w ψ Γ)
      (zeroInsert (zeroIndex (k-r)) (dropConstant (k-r) (derivativeCoeffEquiv k r hrk G)))) :
    (coordinateJacobian (derivativeAtlas k r hrk hD w ψ Γ) G).det =
      actualRetainedJacobian (k-r) hD w ψ Γ (dropConstant (k-r) (derivativeCoeffEquiv k r hrk G)) := by
  classical
  let e := derivativeIndex k r hrk
  let f := squareFullOutput (k-r) hD w ψ Γ
  have hS : DifferentiableAt ℝ f (G ∘ e) :=
    (fullRowReindex (k-r) hD w).differentiableAt.comp _ (hF.differentiableAt le_rfl)
  exact (coordinateJacobian_reindex e f G hS).trans
    (squareFullOutput_det (k-r) hD w ψ Γ (derivativeCoeffEquiv k r hrk G) hF h0)

end PaperI.ParentLift
