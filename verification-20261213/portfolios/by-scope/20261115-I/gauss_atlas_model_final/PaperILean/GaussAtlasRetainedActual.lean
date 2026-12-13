import PaperILean.GaussAtlasNearModel
import PaperILean.GaussAtlasActualConstant

/-! The full actual matrix bound descends to the original N_k-dimensional
map by deleting exactly the global constant row and column. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set MvPolynomial Matrix CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert zeroInsert_drop)
open scoped Topology

private theorem normalValue_eval_origin {k : ℕ} (R : FullCoefficients k) :
    normalValue k R 0 0 = R (zeroIndex k) := by
  classical
  rw [normalValue_expansion]
  have h (c : FullIndex k) : eval (0 : Fin 3 → ℝ)
      (NormalFiltrationAction.normalDerivative 0 (QuadraticGridRestriction.sourceMonomial c.val)) =
        if c=zeroIndex k then 1 else 0 := by
    change eval (0 : Fin 3 → ℝ) (QuadraticGridRestriction.sourceMonomial c.val) = _
    by_cases hc : c=zeroIndex k
    · subst c
      simp [zeroIndex,QuadraticGridRestriction.sourceMonomial]
    · have hi : ∃ i : Fin 3, c.val i≠0 := by
        by_contra! h
        apply hc
        apply Subtype.ext
        exact funext h
      obtain ⟨i,hi⟩ := hi
      fin_cases i
      · change c.val 0≠0 at hi
        simp [QuadraticGridRestriction.sourceMonomial,map_mul,map_pow,eval_X,hi,if_neg hc,zero_pow]
      · change c.val 1≠0 at hi
        simp [QuadraticGridRestriction.sourceMonomial,map_mul,map_pow,eval_X,hi,if_neg hc,zero_pow]
      · change c.val 2≠0 at hi
        simp [QuadraticGridRestriction.sourceMonomial,map_mul,map_pow,eval_X,hi,if_neg hc,zero_pow]
  simp_rw [h]
  simp [mul_ite]

theorem reference_preserves_constantCoeff (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) (R : FullCoefficients k) :
    referenceFullEquiv k G R (zeroIndex k) = R (zeroIndex k) := by
  rw [← normalValue_eval_origin (referenceFullEquiv k G R),← normalValue_eval_origin R,referenceFullEquiv_normal]
  have hz : pointInReference (G : Tangent →L[ℝ] Tangent) 0 = 0 := by
    have h00 : (![0,0] : Tangent) = 0 := by ext i; fin_cases i <;> rfl
    unfold pointInReference
    simp only [Pi.zero_apply,h00,map_zero]
    ext i
    fin_cases i <;> rfl
  rw [hz]

theorem referenceBasis_preserves_constantCoeff (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) (c : FullIndex k) :
    referenceBasis k G c (zeroIndex k) = (Pi.single c (1:ℝ) : FullCoefficients k) (zeroIndex k) := by
  have h := reference_preserves_constantCoeff k G (referenceBasis k G c)
  change referenceFullEquiv k G ((referenceFullEquiv k G).symm (Pi.single c 1)) (zeroIndex k) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem atlasDet_abs_gauge {k : ℕ} (e e' : Rows k ≃ FullIndex k) (A : Matrix (Rows k) (FullIndex k) ℝ) :
    |atlasDet e A|=|atlasDet e' A| := by
  let q := e.trans e'.symm
  have h : A.submatrix id e = (A.submatrix id e').submatrix (Equiv.refl (Rows k)) q := by
    ext i j
    change A i (e j) = A i (e' (e'.symm (e j)))
    rw [Equiv.apply_symm_apply]
  rw [atlasDet,atlasDet,h,Matrix.abs_det_submatrix_equiv_equiv]

def actualReducedReferenceJacobian (k m : ℕ) (w : Bool) (a : NonconstantCoefficients k)
    (d : GaussData (2*k)) (G : Tangent ≃L[ℝ] Tangent) : Matrix (RetainedRows k w) (RetainedRows k w) ℝ :=
  fun r c => fderiv ℝ (gaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
      (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d)) a
      (dropConstant k (referenceBasis k G (constantGaussGauge k w c.val))) r

/-- No coefficient is discarded except the verified global constant, and
no row in the normal, graph or lower parent blocks is lost. -/
theorem actualReducedReferenceJacobian_det {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (a : NonconstantCoefficients k) (d : GaussData (2*k)) (G : Tangent ≃L[ℝ] Tangent)
    (H : ℝ) (K : Set (GaussParameters k (GaussData (2*k))))
    (hK : NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) H K)
    (hq : (zeroInsert (zeroIndex k) a,d) ∈ K) :
    |(actualReducedReferenceJacobian k m w a d G).det| =
      |atlasDet (coefficientGauge k) (externalGaussJacobian k (m-1) w (selectedPhysicalGraph k (m-1))
        (selectedGaussInverse k (m-1)) (zeroInsert (zeroIndex k) a,d) (referenceBasis k G))| := by
  let F := zeroInsert (zeroIndex k) a
  let q : GaussParameters k (GaussData (2*k)) := (F,d)
  let C := selectedPhysicalGraph k (m-1)
  let Y := selectedGaussInverse k (m-1)
  let ψ := fixedGaussSeed k (2*k) d
  let R := fixedGaussReference (2*k) d
  let V := referenceBasis k G
  let M := externalGaussJacobian k (m-1) w C Y q V
  have hSeed0 : ψ 0=0 := (fixedGaussSeed_applies k (2*k) F d 0).trans (hK.seedCenter q hq)
  have hSeed : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0 := by
    let I : Tangent → GaussJointInput k (GaussData (2*k)) := fun u => ((0,d),u)
    have hI : ContDiff ℝ (2*k+1 : ℕ) I := contDiff_const.prodMk contDiff_id
    exact ((readGaussSeed_polynomial_bound k (2*k) (2*k+1)).1.comp hI).contDiffAt
  have hCs : ContDiffAt ℝ (2*k+1 : ℕ) C (F,0) := (hK.graphSmooth q hq).of_le
    (coe_order_le (show 2*k+1 ≤ 2*k+3 by omega))
  have hYs : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,ψ 0) := by
    rw [hSeed0]
    exact (hK.gaussSmooth q hq).of_le (coe_order_le (Nat.le_succ (2*k+1)))
  have hCY : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (ψ 0)) := by
    have h0 : Y (F,0)=0 := hK.gaussCenter q hq
    rw [hSeed0,show sectionGaussY Y F 0=0 by ext i; fin_cases i <;> simp [sectionGaussY,h0]]
    exact hCs
  have hDiff := fullGaussAtlas_contDiffAt (m := m) w C Y ψ R F hSeed hYs hCs hCY
  have hRows (r : Rows k) : ContDiffAt ℝ (2*k+1 : ℕ) (parametricAtlasRow k (m-1) r.1.val C Y) (q,0) := by
    obtain ⟨D,_,e,h⟩ := actualGauss_JointJetBound k (m-1) r.1.val
    have hw := h F d H C Y hK.Hbound (hK.parameters q hq) (hK.seedCenter q hq) (hK.graphCenter q hq)
      (hK.gaussCenter q hq) (hK.graphSmooth q hq) (hK.gaussSmooth q hq)
      (hK.graphRoot q hq) (hK.gaussRoot q hq) (hK.normalNonzero q hq) (hK.normalInverse q hq)
      (hK.curvatureNonzero q hq) (hK.curvatureInverse q hq)
    exact hw.1.of_le (coe_order_le (Nat.le_succ (2*k+1)))
  have hM (r : Rows k) (c : FullIndex k) := externalGaussJacobian_entry (m := m) rfl w C Y F d V r c (hRows r)
  have hConst (r : Rows k) : M r (zeroIndex k) = (Pi.single (constantRow k w) 1 : Rows k → ℝ) r := by
    change externalGaussJacobian k (m-1) w C Y q V r (zeroIndex k)=_
    rw [hM r (zeroIndex k),show V (zeroIndex k)=Pi.single (zeroIndex k) 1 from referenceFullEquiv_symm_constant k G]
    exact actualGaussAtlas_constant_column hm w ψ R F r (hDiff.differentiableAt le_rfl)
  have he : actualReducedReferenceJacobian k m w a d G = Matrix.of fun r c : RetainedRows k w =>
      M r.val (constantGaussGauge k w c.val) := by
    ext r c
    let t := constantGaussGauge k w c.val
    have ht : t ≠ zeroIndex k := by
      dsimp only [t]
      rw [constantGaussGauge_retained]
      exact ((nonconstantIndexEquiv k) (retainedRowsEquiv k w c)).property
    have hV0 : V t (zeroIndex k)=0 := by
      dsimp only [V]
      rw [referenceBasis_preserves_constantCoeff k G t]
      simp [Pi.single_apply,ht.symm]
    have hi : zeroInsertContinuous k (dropConstant k (V t)) = V t := by
      rw [zeroInsertContinuous_apply]
      change zeroInsert (zeroIndex k) (fun i => V t i.val)=V t
      have hz : (Pi.single (zeroIndex k) (0:ℝ) : FullCoefficients k)=0 := by
        ext i
        simp [Pi.single_apply]
      rw [zeroInsert_drop,hV0,hz,sub_zero]
    have hDer := (gaussAtlas_fderiv w C Y ψ R a hDiff).fderiv
    change fderiv ℝ (gaussAtlas k m w C Y ψ R) a (dropConstant k (V t)) r = M r.val t
    rw [hDer]
    change (fderiv ℝ (fullGaussAtlas k m w C Y ψ R) F) (zeroInsertContinuous k (dropConstant k (V t))) r.val = _
    rw [hi]
    have hrow : (fderiv ℝ (fullGaussAtlas k m w C Y ψ R) F) (V t) r.val =
        fderiv ℝ (fun P => fullGaussAtlas k m w C Y ψ R P r.val) F (V t) := by
      have hh := (ContinuousLinearMap.proj r.val).hasFDerivAt.comp F (hDiff.differentiableAt le_rfl).hasFDerivAt
      exact congrArg (fun T : FullCoefficients k →L[ℝ] ℝ => T (V t)) hh.fderiv.symm
    rw [hrow]
    exact (hM r.val t).symm
  rw [he,← atlasDet_remove_global_constant w M hConst,atlasDet_abs_gauge _ (coefficientGauge k)]

end PaperI.GaussAtlas
