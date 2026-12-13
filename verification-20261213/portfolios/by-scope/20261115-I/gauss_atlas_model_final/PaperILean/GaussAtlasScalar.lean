import PaperILean.GaussAtlasOutputs

/-! Pointwise derivative identities for the complete coefficient family.
All scalar normal orders appear, including zero, and the exact off-slice
normal root and moving Gauss inverse supply their respective corrections. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

def graphDirection {k : ℕ} (C : FullCoefficients k × Tangent → ℝ)
    (F R : FullCoefficients k) (v : Tangent) : ℝ :=
  fderiv ℝ (fun P => C (P,v)) F R

def variationScalar {k : ℕ} (r : ℕ) (C : FullCoefficients k × Tangent → ℝ)
    (F R : FullCoefficients k) (v : Tangent) : ℝ :=
  normalValue k R r (graphPhysicalPoint C (F,v))

theorem physicalScalar_direction {k : ℕ} (r : ℕ) (C : FullCoefficients k × Tangent → ℝ)
    (F R : FullCoefficients k) (v : Tangent) (hC : ContDiffAt ℝ 1 C (F,v)) :
    fderiv ℝ (fun P => physicalScalar r C (P,v)) F R =
      variationScalar r C F R v + physicalScalar (r+1) C (F,v) * graphDirection C F R v := by
  have hL : HasDerivAt (fun t : ℝ => F+t • R) R 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const R).const_add F)
  have hg : DifferentiableAt ℝ (fun P => C (P,v)) F :=
    (hC.comp F (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt le_rfl
  have hG := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  have hG' : HasDerivAt (fun t : ℝ => C (F+t • R,v)) (graphDirection C F R v) 0 := hG
  have hD := normalValue_hasDerivAt_graph_line k r F R v hG'
  have hD' : HasDerivAt (fun t : ℝ => physicalScalar r C (F+t • R,v))
      (variationScalar r C F R v + physicalScalar (r+1) C (F,v) * graphDirection C F R v) 0 := by
    simpa only [physicalScalar,variationScalar,graphPhysicalPoint,zero_smul,add_zero] using hD
  have hS : DifferentiableAt ℝ (fun P => physicalScalar r C (P,v)) F :=
    ((physicalScalar_contDiffAt r C _ hC).comp F
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt le_rfl
  exact (hS.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)).deriv.symm.trans hD'.deriv

theorem actualGraph_direction {k : ℕ} (n : ℕ) (C : FullCoefficients k × Tangent → ℝ)
    (F R : FullCoefficients k) (v : Tangent) (hC : ContDiffAt ℝ 1 C (F,v))
    (hRoot : ∀ᶠ P in 𝓝 F, physicalScalar n C (P,v) = 0)
    (hκ : physicalScalar (n+1) C (F,v) ≠ 0) :
    graphDirection C F R v = -(variationScalar n C F R v) / physicalScalar (n+1) C (F,v) := by
  have hzero : (fun P => physicalScalar n C (P,v)) =ᶠ[𝓝 F] fun _ => (0 : ℝ) := hRoot
  have hd := physicalScalar_direction n C F R v hC
  rw [hzero.fderiv_eq,fderiv_const] at hd
  change 0 = _ at hd
  apply (eq_div_iff hκ).mpr
  linear_combination -hd

theorem gaussScalarInSeed_direction {k : ℕ} (r : ℕ) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (F R : FullCoefficients k) (u : Tangent)
    (hC : ContDiffAt ℝ 2 C (F,sectionGaussY Y F (ψ u)))
    (hY : ContDiffAt ℝ 1 Y (F,ψ u))
    (hRootGauss : ∀ᶠ P in 𝓝 F, graphDy C P (sectionGaussY Y P (ψ u)) = ψ u 0)
    (hCurv : fderiv ℝ (graphDy C F) (sectionGaussY Y F (ψ u)) yDirection ≠ 0) :
    let v := sectionGaussY Y F (ψ u)
    fderiv ℝ (fun P => gaussScalarInSeed r C Y ψ (P,u)) F R =
      variationScalar r C F R v + physicalScalar (r+1) C (F,v) * graphDirection C F R v -
      fderiv ℝ (fun w => physicalScalar r C (F,w)) v yDirection *
        (fderiv ℝ (graphDirection C F R) v yDirection /
          fderiv ℝ (graphDy C F) v yDirection) := by
  have hc := hC.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hS := (physicalScalar_contDiffAt r C _ hc).differentiableAt le_rfl
  have hY' : DifferentiableAt ℝ (fun P => Y (P,ψ u)) F :=
    (hY.comp F (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt le_rfl
  change fderiv ℝ (fun P => physicalScalar r C (P,sectionGaussY Y P (ψ u))) F R = _
  rw [scalar_fixed_gauss_direction (physicalScalar r C) Y F R (ψ u) hS hY',
    physicalScalar_direction r C F R _ hc,gaussY_fixed_direction C Y F R (ψ u) hC hY' hRootGauss hCurv]
  simp only [graphDirection,neg_div,mul_neg,sub_eq_add_neg]
  rfl

end PaperI.GaussAtlas
