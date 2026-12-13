import PaperILean.GaussAtlasQuadraticModel
import PaperILean.StrongAtlasReducedMap

/-! The derivative of the full Gauss map, computed in the common fixed
reference basis. The literal ordinary constant is the one quotient row. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Matrix StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (Orders)
open scoped Topology

theorem fullGaussAtlas_contDiffAt {k m : ℕ} (w : Bool)
    (C Y : FullCoefficients k × Tangent → ℝ) (ψ : Tangent → Tangent)
    (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k)
    (hψ : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0) (hY : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,ψ 0))
    (hC : ContDiffAt ℝ (2*k+1 : ℕ) C (F,0))
    (hCY : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (ψ 0))) :
    ContDiffAt ℝ 1 (fullGaussAtlas k m w C Y ψ G) F := by
  apply contDiffAt_pi.mpr
  intro a
  let t := (rowPair w a).1 + (rowPair w a).2
  have hS := (rowGerm_contDiffAt (m := m) C Y ψ G F a hψ hY hC hCY).of_le
    (by exact_mod_cast (Nat.add_le_add_right (rowPair_totalOrder w a) 1) :
      ((t+1 : ℕ) : WithTop ℕ∞) ≤ (2*k+1 : ℕ))
  have h := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv (rowGerm m C Y ψ G a)
    (F,0) 1 t (by simpa only [Nat.add_comm 1 t] using hS)
  have hread := (DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const h
    (spatialSlots (rowPair w a).1 (rowPair w a).2)).comp F (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [fullGaussAtlas,spatialTaylorCoeff,smul_eq_mul,Function.comp_apply,t] using
    hread.const_smul ((((rowPair w a).1.factorial : ℝ) * ((rowPair w a).2.factorial : ℝ))⁻¹)

def keepGaussRows (k : ℕ) (w : Bool) : (Rows k → ℝ) →L[ℝ] (RetainedRows k w → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.val

theorem gaussAtlas_fderiv {k m : ℕ} (w : Bool)
    (C Y : FullCoefficients k × Tangent → ℝ) (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent)
    (a : NonconstantCoefficients k)
    (h : ContDiffAt ℝ 1 (fullGaussAtlas k m w C Y ψ G) (zeroInsert (zeroIndex k) a)) :
    HasFDerivAt (gaussAtlas k m w C Y ψ G)
      (((keepGaussRows k w).comp (fderiv ℝ (fullGaussAtlas k m w C Y ψ G)
        (zeroInsert (zeroIndex k) a))).comp (zeroInsertContinuous k)) a := by
  have hI : HasFDerivAt (fun x => zeroInsert (zeroIndex k) x) (zeroInsertContinuous k) a := by
    have he : (zeroInsertContinuous k : NonconstantCoefficients k → FullCoefficients k) =
        (fun x => zeroInsert (zeroIndex k) x) := funext (zeroInsertContinuous_apply k)
    rw [← he]
    exact (zeroInsertContinuous k).hasFDerivAt
  exact (keepGaussRows k w).hasFDerivAt.comp a ((h.differentiableAt le_rfl).hasFDerivAt.comp a hI)

def fullGaussJacobian (k m : ℕ) (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (G : Tangent ≃L[ℝ] Tangent) (F : FullCoefficients k) :
    Matrix (Rows k) (FullIndex k) ℝ :=
  fun a c => fderiv ℝ (fun P => fullGaussAtlas k m w C Y ψ G P a) F
    ((referenceFullEquiv k G).symm (Pi.single c 1))

theorem model_fullGaussJacobian {k m : ℕ} (n : Orders k) (hn : n.val = m-1) (hnPos : 1 ≤ n.val)
    (hk : 1 ≤ k) (w : Bool) (F : FullCoefficients k) (f : Polynomial ℝ) (r b d ℓ ℓz K A B C' : ℝ)
    (G : Tangent ≃L[ℝ] Tangent)
    (hF : ∀ x : ℝ, ∀ v : Tangent, normalValue k F 0 ![x,v 0,v 1] =
      f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K)
    (hQ : ∀ u : Tangent, physicalQuadratic r b d (G u) = MvPolynomial.eval u (quadraticGraph A B C'))
    (hnz : profileValue f K n.val = 0) (hκ : profileValue f K (n.val+1) ≠ 0) (hr : r ≠ 0) :
    ∃ C Y : FullCoefficients k × Tangent → ℝ,
      C (F,0) = 0 ∧ Y (F,0) = 0 ∧
      ContDiffAt ℝ (2*k+3 : ℕ) C (F,0) ∧ ContDiffAt ℝ (2*k+2 : ℕ) Y (F,0) ∧
      (∀ᶠ q in 𝓝 (F,(0 : Tangent)), physicalScalar n.val C q = 0) ∧
      (∀ᶠ q in 𝓝 (F,(0 : Tangent)), graphDy C q.1 (sectionGaussY Y q.1 q.2) = q.2 0) ∧
      (∀ᶠ u in 𝓝 ((F,(0 : Tangent)),(0 : ℝ)), normalEquation k n.val u = 0 → u.2 = C u.1) ∧
      (∀ᶠ u in 𝓝 ((F,(0 : Tangent)),(0 : ℝ)), gaussEquation C u = 0 → u.2 = Y u.1) ∧
      fderiv ℝ (graphDy C F) 0 yDirection = r ∧
      ContDiffAt ℝ 1 (fullGaussAtlas k m w C Y (affineGaussSeed r b G) G) F ∧
      fullGaussJacobian k m w C Y (affineGaussSeed r b G) G F =
        modelMovingMatrix k n w A B C' (profileValue f K (n.val+1)) ℓ r (G.symm yDirection) (profileValue f K) := by
  obtain ⟨C,Y,hC0,hY0,hC,hY,hRoot,hGauss,hCu,hYu,hM⟩ := actualQuadraticGaussModel n.val (2*k+2) hnPos (by omega)
    F f r b d ℓ ℓz K A B C' G hF hQ hnz hκ hr
  have hC' : ContDiffAt ℝ (2*k+1 : ℕ) C (F,0) := hC.of_le (by exact_mod_cast (show 2*k+1 ≤ 2*k+3 by omega))
  have hYs : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,0) := hY.of_le (by exact_mod_cast Nat.le_succ (2*k+1))
  have hψ := (affineGaussSeed_contDiff r b G (2*k+1 : ℕ)).contDiffAt (x := (0 : Tangent))
  have hψ0 : affineGaussSeed r b G 0 = 0 := by ext i; fin_cases i <;> simp [affineGaussSeed]
  have hY' : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,affineGaussSeed r b G 0) := by rwa [hψ0]
  have hCY : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (affineGaussSeed r b G 0)) := by
    have hz : sectionGaussY Y F (affineGaussSeed r b G 0) = 0 := by
      rw [hψ0]; ext i; fin_cases i <;> simp [sectionGaussY,hY0]
    rwa [hz]
  refine ⟨C,Y,hC0,hY0,hC,hY,hRoot,hGauss,hCu,hYu,hM.curvature.self_of_nhds,
    fullGaussAtlas_contDiffAt w C Y _ G F hψ hY' hC' hCY,?_⟩
  ext a c
  exact fullGaussAtlas_affine_model_entry n hn hnPos w C Y F _ G A B C' ℓ ℓz r _
    hκ hr hψ hψ0 hY0 hC' hYs hRoot hGauss hM a c hk

def constantGaussGauge (k : ℕ) (w : Bool) : Rows k ≃ FullIndex k :=
  let er := (retainedRowsEquiv k w).trans (nonconstantIndexEquiv k)
  (Equiv.sumCompl (fun r : Rows k => r = constantRow k w)).symm.trans
    ((Equiv.sumCongr (Equiv.ofUnique _ _) er).trans
      (Equiv.sumCompl (fun c : FullIndex k => c = zeroIndex k)))

theorem constantGaussGauge_normal (k : ℕ) (w : Bool) :
    constantGaussGauge k w (constantRow k w) = zeroIndex k := by
  classical
  unfold constantGaussGauge
  rw [Equiv.trans_apply,Equiv.sumCompl_apply_symm_of_pos
    (fun r : Rows k => r = constantRow k w) (constantRow k w) rfl]
  rfl

theorem constantGaussGauge_retained (k : ℕ) (w : Bool) (a : RetainedRows k w) :
    constantGaussGauge k w a.val = ((nonconstantIndexEquiv k) (retainedRowsEquiv k w a)).val := by
  classical
  unfold constantGaussGauge
  rw [Equiv.trans_apply,Equiv.sumCompl_apply_symm_of_neg
    (fun r : Rows k => r = constantRow k w) a.val a.property]
  rfl

/-- The actual row/column quotient, without reference to entries of the
omitted row away from the constant column. -/
theorem atlasDet_remove_global_constant {k : ℕ} (w : Bool)
    (M : Matrix (Rows k) (FullIndex k) ℝ)
    (hConst : ∀ a, M a (zeroIndex k) = (Pi.single (constantRow k w) (1 : ℝ) : Rows k → ℝ) a) :
    atlasDet (constantGaussGauge k w) M =
      (Matrix.of fun a c : RetainedRows k w => M a.val (constantGaussGauge k w c.val)).det := by
  classical
  let e := constantGaussGauge k w
  let eo : Unit ⊕ RetainedRows k w ≃ Rows k :=
    (Equiv.sumCongr (Equiv.ofUnique _ _) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun r : Rows k => r = constantRow k w))
  have hMat : (M.submatrix id e).submatrix eo eo =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
        (fun _ a => M (constantRow k w) (e a.val)) 0
        (Matrix.of fun a c : RetainedRows k w => M a.val (e c.val)) := by
    ext a c
    rcases a with a|a <;> rcases c with c|c
    · cases a; cases c
      change M (constantRow k w) (e (constantRow k w)) = 1
      rw [constantGaussGauge_normal,hConst,Pi.single_eq_same]
    · rfl
    · cases c
      change M a.val (e (constantRow k w)) = 0
      rw [constantGaussGauge_normal,hConst,Pi.single_eq_of_ne a.property]
    · rfl
  have hD := congrArg Matrix.det hMat
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hD
  exact hD

end PaperI.GaussAtlas
