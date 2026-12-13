import PaperILean.NullSliceLiteralRows
import PaperILean.NullSliceCanonicalAtlas
import PaperILean.OriginalNormalGraphSmooth
import Mathlib.Topology.Order.Compact

/-! Bounds for the literal original-coordinate graph Taylor rows. Uniform
constants on the normalized coefficient cube are obtained from the same
joint graph selected for the moving atlas. -/

noncomputable section
namespace PaperI.NullSlice

open Set Filter
open scoped Topology
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

def unitPivotCoefficientCube (D : ℕ) : Set (NonconstantCoefficients D) :=
  Metric.closedBall 0 1 ∩
    ({a | normalAtParameter D (a,0) 1 0 = 0} ∩ {a | normalAtParameter D (a,0) 2 0 = 1})

private theorem normalAtZero_continuous (D r : ℕ) :
    Continuous (fun a : NonconstantCoefficients D => normalAtParameter D (a,0) r 0) := by
  let L := fun a : NonconstantCoefficients D => ((a, (0 : Tangent)), (0 : ℝ))
  have hL : Continuous L := (continuous_id.prodMk continuous_const).prodMk continuous_const
  let P := fun q : CoefficientParameters D × ℝ => normalAtParameter D q.1 r q.2
  have hP : ContDiff ℝ 0 P := normalAtParameter_joint_contDiff D r 0
  have hc : Continuous P := hP.continuous
  change Continuous (P ∘ L)
  exact hc.comp hL

theorem unitPivotCoefficientCube_compact (D : ℕ) : IsCompact (unitPivotCoefficientCube D) := by
  unfold unitPivotCoefficientCube
  apply (isCompact_closedBall _ _).inter_right
  exact (isClosed_eq (normalAtZero_continuous D 1) continuous_const).inter
    (isClosed_eq (normalAtZero_continuous D 2) continuous_const)

private theorem spatialTaylorCoeff_parameter_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E × Tangent → ℝ) (F : E) (i j : ℕ)
    (hS : ContDiffAt ℝ (i+j+1 : ℕ) S (F,0)) :
    ContDiffAt ℝ 1 (fun P => spatialTaylorCoeff i j (fun u => S (P,u))) F := by
  have h := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv S
    (F,0) 1 (i+j) (by simpa only [Nat.add_comm 1 (i+j)] using hS)
  have hread := (DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const h
    (spatialSlots i j)).comp F (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [spatialTaylorCoeff,smul_eq_mul,Function.comp_apply] using
    hread.const_smul (((i.factorial : ℝ) * (j.factorial : ℝ))⁻¹)

/-- Every fixed Taylor row through total order 2D+2 is uniformly bounded
on the same cube, with its bound chosen before the graph and coefficients. -/
theorem centeredGraphRoot_unitPivot_rowBound (D i j : ℕ) (hij : i+j ≤ 2*D+2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ unitPivotCoefficientCube D,
      |spatialTaylorCoeff i j (fun v => centeredGraphRoot D (a,v))| ≤ C := by
  let f := fun a => |spatialTaylorCoeff i j (fun v => centeredGraphRoot D (a,v))|
  have hc : ContinuousOn f (unitPivotCoefficientCube D) := by
    intro a ha
    have hR : normalAtParameter D (a,0) 1 0 = 0 := ha.2.1
    have hP : normalAtParameter D (a,0) 2 0 ≠ 0 := by rw [ha.2.2]; exact one_ne_zero
    have hs := (centeredGraphRoot_regular a hR hP).2.1
    have hd : ContDiffAt ℝ (i+j+1 : ℕ) (centeredGraphRoot D) (a,0) :=
      hs.of_le (by exact_mod_cast (show i+j+1 ≤ 2*D+3 by omega))
    exact (spatialTaylorCoeff_parameter_contDiff _ a i j hd).continuousAt.abs.continuousWithinAt
  obtain ⟨C,hC⟩ := (unitPivotCoefficientCube_compact D).bddAbove_image hc
  exact ⟨max 1 C,le_max_left _ _,fun a ha => (hC ⟨a,ha,rfl⟩).trans (le_max_right _ _)⟩

theorem spatialTaylorCoeff_rescale (c : Tangent → ℝ) (l : ℝ) (hl : l ≠ 0) (i j : ℕ)
    (hc : ContDiffAt ℝ (i+j : ℕ) c 0) :
    spatialTaylorCoeff i j (fun v => l⁻¹ * c (l • v)) =
      (l⁻¹ * l^(i+j)) * spatialTaylorCoeff i j c := by
  let E := (LinearEquiv.smulOfNeZero ℝ Tangent l hl).toContinuousLinearEquiv
  have hE (v : Tangent) : E v = l • v := rfl
  have hbase : E 0 = 0 := map_zero _
  have hd0 := E.iteratedFDerivWithin_comp_right c uniqueDiffOn_univ
    (x:=0) (mem_univ _) (i+j)
  simp only [preimage_univ,iteratedFDerivWithin_univ,hbase] at hd0
  have hd := congrArg
    (fun D : (Tangent [×(i+j)]→L[ℝ] ℝ) => D (spatialSlots i j)) hd0
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearEquiv.coe_coe,hE,
    ContinuousMultilinearMap.map_smul_univ,Fin.prod_const,Finset.card_univ,Fintype.card_fin] at hd
  have hc' : ContDiffAt ℝ (i+j : ℕ) (c ∘ E) 0 :=
    (hbase.symm ▸ hc).comp 0 E.contDiff.contDiffAt
  change spatialTaylorCoeff i j (l⁻¹ • (c ∘ E)) = _
  unfold spatialTaylorCoeff
  rw [iteratedFDeriv_const_smul_apply hc']
  simp only [ContinuousMultilinearMap.smul_apply,hd,smul_eq_mul]
  ring

/-- Apply the unit-pivot estimate to an exactly rescaled original graph.
The required graph identity is an equality of the actual centered root
germs and is insensitive to the chosen total representatives. -/
theorem originalGraph_rowBound_of_unitPivot_rescale (D i j : ℕ) (hij : i+j ≤ 2*D+2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℝ), 0 < l → l ≤ 1 →
      ∀ (c : Tangent → ℝ), ContDiffAt ℝ (i+j : ℕ) c 0 →
      ∀ a ∈ unitPivotCoefficientCube D,
      (fun v => centeredGraphRoot D (a,v)) =ᶠ[𝓝 (0 : Tangent)]
        (fun v => l⁻¹ * c (l • v)) →
      |spatialTaylorCoeff i j c| ≤ C * (l⁻¹)^(i+j) := by
  obtain ⟨C,hC,hCbound⟩ := centeredGraphRoot_unitPivot_rowBound D i j hij
  refine ⟨C,hC,?_⟩
  intro l hl hlup c hc a ha he
  have heq := spatialTaylorCoeff_eq_of_germ i j he
  have hb := hCbound a ha
  rw [heq,spatialTaylorCoeff_rescale c l hl.ne' i j hc,abs_mul,
    abs_of_pos (mul_pos (inv_pos.mpr hl) (pow_pos hl _))] at hb
  have hprod : |spatialTaylorCoeff i j c| ≤ C * (l * (l⁻¹)^(i+j)) := by
    have hm := mul_le_mul_of_nonneg_left hb
      (mul_nonneg hl.le (pow_nonneg (inv_nonneg.mpr hl.le) (i+j)))
    have hInv : (l * l⁻¹^(i+j)) * (l⁻¹ * l^(i+j)) = 1 := by
      calc
        _ = (l * l⁻¹) * (l⁻¹ * l)^(i+j) := by rw [mul_pow]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hl.ne',inv_mul_cancel₀ hl.ne',one_pow,mul_one]
    rwa [← mul_assoc,hInv,one_mul,mul_comm (l * l⁻¹^(i+j)) C] at hm
  exact hprod.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hl.le) _) hlup)
      (zero_le_one.trans hC))

/-- An identity of rescaled original normal equations determines the
rescaled graph by uniqueness at the *same* zero center. -/
theorem centeredRescaledEquation_graph {k D n : ℕ}
    (F : CoefficientSpace k) (a : NonconstantCoefficients D)
    (ha : a ∈ unitPivotCoefficientCube D)
    (c : Tangent → ℝ) (hc0 : c 0 = 0) (hc : ContinuousAt c 0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F n ![c v,v 0,v 1] = 0)
    (l b : ℝ) (hl : l ≠ 0)
    (hEq : ∀ (v : Tangent) (x : ℝ), normalAtParameter D (a,v) 1 x =
      b * originalNormalPhase F n ![l*x,l*v 0,l*v 1]) :
    (fun v => centeredGraphRoot D (a,v)) =ᶠ[𝓝 (0:Tangent)] (fun v => l⁻¹*c (l • v)) := by
  let c' := fun (v : Tangent) => l⁻¹*c (l • v)
  have hlin : ContinuousAt (fun v : Tangent => l • v) 0 := continuousAt_const.smul continuousAt_id
  have hT : Tendsto (fun v : Tangent => l • v) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,smul_zero] using hlin
  have hc' : ContinuousAt c' 0 :=
    continuousAt_const.mul (((show ContinuousAt c (l • (0:Tangent)) by simpa using hc)).comp hlin)
  have hc'0 : c' 0 = 0 := by simp [c',hc0]
  have hG : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter D (a,v) 1 (c' v) = 0 := by
    filter_upwards [hT.eventually hRoot] with v hv
    rw [hEq]
    change b * originalNormalPhase F n ![l*(l⁻¹*c (l • v)),l*v 0,l*v 1] = 0
    rw [← mul_assoc,mul_inv_cancel₀ hl,one_mul]
    change originalNormalPhase F n ![c (l • v),l*v 0,l*v 1] = 0 at hv
    rw [hv,mul_zero]
  have hP : normalAtParameter D (a,0) 2 0 ≠ 0 := by rw [ha.2.2]; exact one_ne_zero
  obtain ⟨_,_,_,_,_,he⟩ := centeredGraphRoot_open_data a c' hc'0 hc' hG hP
  exact he

end PaperI.NullSlice
