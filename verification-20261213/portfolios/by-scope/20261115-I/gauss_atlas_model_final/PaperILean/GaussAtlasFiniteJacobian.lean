import PaperILean.GaussAtlasComparison
import PaperILean.GaussAtlasDetStability

/-! The complete fixed-external-data Jacobian and its quantitative comparison
in any one conditioned input basis. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology BigOperators

def fixedGaussSeed (k N : ℕ) (d : GaussData N) (u : Tangent) : Tangent := readGaussSeed k N ((0,d),u)

def fixedGaussReference (N : ℕ) (d : GaussData N) : Tangent →L[ℝ] Tangent :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin 2, d.2 (i,j) • ContinuousLinearMap.proj j

theorem fixedGaussSeed_applies (k N : ℕ) (F : FullCoefficients k) (d : GaussData N) (u : Tangent) :
    fixedGaussSeed k N d u = readGaussSeed k N ((F,d),u) := by
  ext i
  simp only [fixedGaussSeed,readGaussSeed_eq]

theorem fixedGaussReference_applies (k N : ℕ) (F : FullCoefficients k) (d : GaussData N) (u : Tangent) :
    fixedGaussReference N d u = readGaussReference k N ((F,d),u) := by
  ext i
  simp [fixedGaussReference,readGaussReference_eq,ContinuousLinearMap.sum_apply]

theorem parametricAtlasRow_eq_fixed (k m n : ℕ) (hn : n=m-1)
    (C Y : FullCoefficients k × Tangent → ℝ) (d : GaussData (2*k))
    (F : FullCoefficients k) (u : Tangent) (a : Rows k) :
    parametricAtlasRow k n a.1.val C Y ((F,d),u) =
      rowGerm m C Y (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) a (F,u) := by
  rw [hn]
  unfold parametricAtlasRow rowGerm
  split
  · rename_i h
    simp only [h,if_true,parametricGraph,graphInReference]
    rw [fixedGaussReference_applies k (2*k) F d u]
  · rename_i h
    simp only [if_neg h,parametricScalar,gaussScalarInSeed]
    rw [fixedGaussSeed_applies k (2*k) F d u]
    rfl

def externalGaussJacobian (k n : ℕ) (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (q : GaussParameters k (GaussData (2*k))) (V : FullIndex k → FullCoefficients k) :
    Matrix (Rows k) (FullIndex k) ℝ :=
  fun a c => ambientTaylorJacobianEntry (parametricAtlasRow k n a.1.val C Y)
    (rowPair w a).1 (rowPair w a).2 q (V c,0)

/-- This is the literal derivative on every complete parent coefficient
column with the rounded external data fixed. -/
theorem externalGaussJacobian_entry {k m n : ℕ} (hn : n=m-1) (w : Bool)
    (C Y : FullCoefficients k × Tangent → ℝ) (F : FullCoefficients k) (d : GaussData (2*k))
    (V : FullIndex k → FullCoefficients k) (a : Rows k) (c : FullIndex k)
    (hS : ContDiffAt ℝ (2*k+1 : ℕ) (parametricAtlasRow k n a.1.val C Y) ((F,d),0)) :
    externalGaussJacobian k n w C Y (F,d) V a c =
      fderiv ℝ (fun P => fullGaussAtlas k m w C Y (fixedGaussSeed k (2*k) d)
        (fixedGaussReference (2*k) d) P a) F (V c) := by
  let S := parametricAtlasRow k n a.1.val C Y
  let i := (rowPair w a).1
  let j := (rowPair w a).2
  let U := fun q : GaussParameters k (GaussData (2*k)) => spatialTaylorCoeff i j (fun v => S (q,v))
  have he : (fun P => fullGaussAtlas k m w C Y (fixedGaussSeed k (2*k) d)
      (fixedGaussReference (2*k) d) P a) = fun P => U (P,d) := by
    funext P
    change spatialTaylorCoeff i j (fun u => rowGerm _ C Y _ _ a (P,u)) = spatialTaylorCoeff i j (fun u => S ((P,d),u))
    rw [show (fun u => S ((P,d),u)) = _ from funext
      (fun u => parametricAtlasRow_eq_fixed k m n hn C Y d P u a)]
  have hS' : ContDiffAt ℝ (i+j+1 : ℕ) S ((F,d),0) := hS.of_le
    (coe_order_le (Nat.add_le_add_right (rowPair_totalOrder w a) 1))
  have ht := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv S ((F,d),0) 1 (i+j)
    (by simpa only [Nat.add_comm 1 (i+j)] using hS')
  have hread := (DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const ht
    (spatialSlots i j)).comp ((F,d) : GaussParameters k (GaussData (2*k)))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hU : ContDiffAt ℝ 1 U (F,d) := by
    simpa only [U,spatialTaylorCoeff,Function.comp_apply,smul_eq_mul] using
      hread.const_smul (((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹)
  have hdom : HasFDerivAt (fun P : FullCoefficients k => (P,d))
      (ContinuousLinearMap.inl ℝ (FullCoefficients k) (GaussData (2*k))) F :=
    (hasFDerivAt_id F).prodMk (hasFDerivAt_const d F)
  have hD := (hU.differentiableAt le_rfl).hasFDerivAt.comp F hdom
  rw [he]
  change fderiv ℝ U (F,d) (V c,0) = fderiv ℝ (U ∘ fun P => (P,d)) F (V c)
  rw [hD.fderiv]
  rfl

end PaperI.GaussAtlas
