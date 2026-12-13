import PaperILean.GaussAtlasOutputBasis

/-! Determinant conditioning after the fixed restoration of the physical
quadratic graph rows, with the other output coordinates left intact. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Matrix Set StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete (Orders)
open scoped Topology

private theorem pointMatrix_eq_toMatrix {I J : Type} [Fintype I] [DecidableEq I]
    (L : (I → ℝ) →L[ℝ] (J → ℝ)) :
    (Matrix.of fun r : J => fun c : I => L (Pi.single c (1:ℝ)) r) = LinearMap.toMatrix' L.toLinearMap := by
  ext r c
  rw [LinearMap.toMatrix'_apply]
  change L (Pi.single c 1) r = L (fun i => if i=c then 1 else 0) r
  have h : (Pi.single c (1:ℝ) : I → ℝ) = fun i => if i=c then 1 else 0 := by
    funext i
    simp [Pi.single_apply]
  rw [h]

def outputRestoreInverseMatrix {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin 6 ↪ I) (R : Tangent ≃L[ℝ] Tangent) : Matrix I I ℝ :=
  LinearMap.toMatrix' ((restoreOutputJet e R).symm : (I → ℝ) →L[ℝ] (I → ℝ)).toLinearMap

private theorem coordinateJacobian_restore_factor {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (f : (I → ℝ) → J → ℝ) (a : I → ℝ)
    (O : (J → ℝ) ≃L[ℝ] (J → ℝ)) (hf : DifferentiableAt ℝ f a) :
    (Matrix.of fun r : J => fun c : I => fderiv ℝ f a (Pi.single c (1:ℝ)) r) =
      LinearMap.toMatrix' ((O.symm : (J → ℝ) →L[ℝ] (J → ℝ)).toLinearMap) *
        (Matrix.of fun r : J => fun c : I => fderiv ℝ (O ∘ f) a (Pi.single c (1:ℝ)) r) := by
  have hF : fderiv ℝ (O ∘ f) a = (O : (J → ℝ) →L[ℝ] (J → ℝ)).comp (fderiv ℝ f a) :=
    ((O : (J → ℝ) →L[ℝ] (J → ℝ)).hasFDerivAt.comp a hf.hasFDerivAt).fderiv
  simp only [pointMatrix_eq_toMatrix,hF,← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  funext i
  change (fderiv ℝ f a) v i = O.symm (O ((fderiv ℝ f a) v)) i
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem actualRestoredGaussJacobian_factor {k m : ℕ} (n : Orders k) (hn0 : n.val ≠ 0)
    (hg : 2 ≤ k-2*n.val) (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (a : NonconstantCoefficients k) (hD : DifferentiableAt ℝ (actualGaussOutput k m w d) a) :
    actualGaussStandardJacobian k m w a d =
      outputRestoreInverseMatrix (quadraticGraphRowEmbedding k n hn0 hg w) R *
        actualRestoredGaussJacobian (m := m) n hn0 hg w d R a :=
  coordinateJacobian_restore_factor (actualGaussOutput k m w d) a
    (restoreOutputJet (quadraticGraphRowEmbedding k n hn0 hg w) R) hD

theorem outputRestoreInverseMatrix_bounds {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin 6 ↪ I) (R : Tangent ≃L[ℝ] Tangent) (H : ℝ) (hH : 1 ≤ H)
    (hR : ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H) (hRi : ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H)
    (i j : I) : |outputRestoreInverseMatrix e R i j| ≤ 6*H^2 := by
  let L := ((restoreOutputJet e R).symm : (I → ℝ) →L[ℝ] (I → ℝ))
  let v : I → ℝ := Pi.single j 1
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    by_cases h : l=j <;> simp [v,Pi.single_apply,h]
  have hL : ‖L‖ ≤ 6*H^2 := restoreOutputJet_inverse_bound e R H hH hR hRi
  have hM : outputRestoreInverseMatrix e R i j = L v i := by
    exact (congrFun (congrFun (pointMatrix_eq_toMatrix L) i) j).symm
  rw [hM,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (L v) i).trans ((L.le_opNorm v).trans (by
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg L)).trans_eq (mul_one _)
      |>.trans hL))

theorem actualRestoredGaussJacobian_det_lower (k : ℕ) (w : Bool) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ,
    ∀ (m : ℕ) (n : Orders k) (hn0 : n.val ≠ 0) (hg : 2 ≤ k-2*n.val)
      (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) (a : NonconstantCoefficients k) (H δ : ℝ),
      DifferentiableAt ℝ (actualGaussOutput k m w d) a →
      1 ≤ H → ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H → ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H →
      δ ≤ |atlasDet (retainedCoefficientGauge k w) (actualGaussStandardJacobian k m w a d)| →
      δ/(1+C*(6*H^2+1)^(e+1)) ≤
        |atlasDet (retainedCoefficientGauge k w) (actualRestoredGaussJacobian (m := m) n hn0 hg w d R a)| := by
  obtain ⟨C,hC,e,h⟩ := determinant_abs_entry_bound (RetainedRows k w)
  refine ⟨C,hC,e,?_⟩
  intro m n hn0 hg d R a H δ hD hH hR hRi hδ
  let j := quadraticGraphRowEmbedding k n hn0 hg w
  let P := outputRestoreInverseMatrix j R
  let J := actualRestoredGaussJacobian (m := m) n hn0 hg w d R a
  have h₁ : 1 ≤ 6*H^2 := by nlinarith [one_le_pow₀ (n:=2) hH]
  have hP := h P (6*H^2) h₁ (outputRestoreInverseMatrix_bounds j R H hH hR hRi)
  have hsub : (P*J).submatrix id (retainedCoefficientGauge k w) =
      P*(J.submatrix id (retainedCoefficientGauge k w)) := by
    ext i j
    rfl
  have hD' : δ ≤ |P.det| * |atlasDet (retainedCoefficientGauge k w) J| := by
    rw [actualRestoredGaussJacobian_factor (m := m) n hn0 hg w d R a hD] at hδ
    change δ ≤ |((P*J).submatrix id (retainedCoefficientGauge k w)).det| at hδ
    rwa [hsub,Matrix.det_mul,abs_mul] at hδ
  apply (div_le_iff₀ (by positivity : 0<1+C*(6*H^2+1)^(e+1))).mpr
  rw [mul_comm |atlasDet (retainedCoefficientGauge k w) (actualRestoredGaussJacobian (m := m) n hn0 hg w d R a)|]
  exact hD'.trans (mul_le_mul_of_nonneg_right hP (abs_nonneg _))

end PaperI.GaussAtlas
