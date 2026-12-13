import PaperILean.GaussAtlasLocal
import PaperILean.CollarJetCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-! A coefficient entry of the atlas is a joint derivative tensor evaluated
on fixed slots. Model-to-actual comparison differentiates one more time in
the joint parameter and leaves the slots unchanged. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn CollarNet
open scoped Topology BigOperators ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mixedSlots (i j : ℕ) (R : E) : Fin (i+j+1) → E × Tangent :=
  Fin.cons (R,0) (fun l => (0,spatialSlots i j l))

theorem mixedTaylor_coefficient_tensor (S : E × Tangent → ℝ)
    (F R : E) (i j : ℕ) (h : ContDiffAt ℝ (i+j+1 : ℕ) S (F,0)) :
    fderiv ℝ (fun P => spatialTaylorCoeff i j (fun v => S (P,v))) F R =
      ((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹ *
        iteratedFDeriv ℝ (i+j+1) S (F,0) (mixedSlots i j R) := by
  let T := fun q : E × Tangent => iteratedFDeriv ℝ (i+j) S q
  let w := fun l => ((0 : E),spatialSlots i j l)
  let H := fun P : E => T (P,0) w
  have hfin : ((i+j+1 : ℕ) : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞) := by
    intro he
    exact ENat.coe_ne_top _ (WithTop.coe_inj.mp he)
  have hnear : Tendsto (fun P : E => (P,(0:Tangent))) (𝓝 F) (𝓝 (F,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have he : (fun P => iteratedFDeriv ℝ (i+j) (fun v => S (P,v)) 0 (spatialSlots i j)) =ᶠ[𝓝 F] H := by
    filter_upwards [hnear.eventually (h.eventually hfin)] with P hP
    exact iteratedFDeriv_section_apply S _ P 0 (spatialSlots i j)
      (hP.of_le (by exact_mod_cast Nat.le_succ (i+j)))
  have hT : ContDiffAt ℝ 1 T (F,0) := h.iteratedFDeriv_right (by exact_mod_cast (show 1+(i+j) ≤ i+j+1 by omega))
  have hproj : HasFDerivAt (fun q : E => (q,(0:Tangent))) (ContinuousLinearMap.inl ℝ E Tangent) F :=
    (hasFDerivAt_id F).prodMk (hasFDerivAt_const (0 : Tangent) F)
  have hTH : DifferentiableAt ℝ (fun P : E => T (P,0)) F :=
    (hT.differentiableAt le_rfl).comp F hproj.differentiableAt
  have hH : DifferentiableAt ℝ H F := by
    let L := (ContinuousLinearMap.id ℝ ((E × Tangent)[×(i+j)]→L[ℝ] ℝ)).flipMultilinear w
    exact L.differentiableAt.comp F hTH
  have hD : fderiv ℝ H F R = fderiv ℝ T (F,0) (R,0) w := by
    change fderiv ℝ (fun P : E => T (P,0) w) F R = _
    rw [fderiv_continuousMultilinear_apply_const_apply hTH]
    have hh := (hT.differentiableAt le_rfl).hasFDerivAt.comp F hproj
    change HasFDerivAt (fun P : E => T (P,0)) _ F at hh
    rw [hh.fderiv]
    rfl
  have hr : (fun P => spatialTaylorCoeff i j (fun v => S (P,v))) =ᶠ[𝓝 F]
      fun P => ((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹ * H P := by
    filter_upwards [he] with P hP
    unfold spatialTaylorCoeff
    rw [hP]
  rw [hr.fderiv_eq,fderiv_const_mul hH,ContinuousLinearMap.smul_apply,smul_eq_mul,hD,
    iteratedFDeriv_succ_apply_left, mixedSlots,Fin.cons_zero,Fin.tail_cons]

/-- The full tensor has a Lipschitz bound on a convex comparison set, using
only one more joint derivative. The slice constraint can stay in force along
this comparison while the tensors still contain all off-slice directions. -/
theorem parameterTensor_lipschitz (S : E × Tangent → ℝ)
    (q : ℕ) (K : Set E) (hK : Convex ℝ K) (B : ℝ)
    (hS : ∀ F ∈ K, ContDiffAt ℝ (q+1 : ℕ) S (F,0))
    (hB : ∀ F ∈ K, ‖iteratedFDeriv ℝ (q+1) S (F,0)‖ ≤ B)
    (F F' : E) (hF : F ∈ K) (hF' : F' ∈ K) :
    ‖iteratedFDeriv ℝ q S (F',0) - iteratedFDeriv ℝ q S (F,0)‖ ≤ B * ‖F'-F‖ := by
  let J := fun P : E => iteratedFDeriv ℝ q S (P,(0:Tangent))
  let T := iteratedFDeriv ℝ q S
  let I := ContinuousLinearMap.inl ℝ E Tangent
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp [I,Prod.norm_def]
  have hD (P : E) (hP : P ∈ K) : HasFDerivAt J ((fderiv ℝ T (P,0)).comp I) P := by
    have hT : ContDiffAt ℝ 1 T (P,0) := (hS P hP).iteratedFDeriv_right
      (by exact_mod_cast (show 1+q ≤ q+1 by omega))
    have hi : HasFDerivAt (fun v : E => (v,(0:Tangent))) I P :=
      (hasFDerivAt_id P).prodMk (hasFDerivAt_const (0 : Tangent) P)
    exact (hT.differentiableAt le_rfl).hasFDerivAt.comp P hi
  apply hK.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := J) (C := B)
    (fun P hP => (hD P hP).differentiableAt) _ hF hF'
  intro P hP
  rw [(hD P hP).fderiv]
  calc
    _ ≤ ‖fderiv ℝ T (P,0)‖ * ‖I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ T (P,0)‖ := mul_le_of_le_one_right (norm_nonneg (fderiv ℝ T (P,0))) hI
    _ ≤ B := by rw [show T = _ from rfl,norm_fderiv_iteratedFDeriv]; exact hB P hP

end PaperI.GaussAtlas
