import PaperILean.OriginalGaussLocalWindow
import PaperILean.OriginalGaussFrozenCoefficientBounds

/-! The selected original-frame Gauss coordinates are translations in the
two parameter variables. The lifted physical coordinates are carried by
the same original affine map, with all positive normal orders retained. -/
noncomputable section
namespace PaperI
open Set Filter
open scoped Topology

def originalGaussParameterTranslate (g : Fin 6 → ℝ) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![a 0 + g 0, a 1 + g 5]

def originalGaussRootTransport (g : Fin 6 → ℝ) (a w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![w 0 + g 0 * w 1 + g 1 * a 1 + g 2, w 1 + g 3 * a 1 + g 4]

private theorem gaussFrameLinear_direction (g : Fin 6 → ℝ) (p : ℝ) :
    frameLinearMap (originalUpperLinearMatrix g) (![p,1,0] : PhysicalSpace) =
      (![p + g 0,1,0] : PhysicalSpace) := by
  rw [frameLinearMap_apply]
  ext i
  fin_cases i <;> simp [originalUpperLinearMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem originalGauss_equations_fixed_frame {k n : ℕ} (F : CoefficientSpace k) (hn : 1 ≤ n)
    (g : Fin 6 → ℝ) (a w : Fin 2 → ℝ) :
    originalGaussParameterEquations (originalUpperCoefficientPullback F g) n (a,w) =
      originalGaussParameterEquations F n
        (originalGaussParameterTranslate g a, originalGaussRootTransport g a w) := by
  let J := originalUpperCoefficientPullback F g
  let x : PhysicalSpace := ![w 0,w 1,a 1]
  let H := originalNormalPhase F n
  have hp : originalNormalPhase J n = H ∘ originalUpperAffineEval g :=
    funext (originalUpperCoefficientPullback_normal F g n hn)
  have hx : originalUpperAffineEval g x =
      (![originalGaussRootTransport g a w 0,originalGaussRootTransport g a w 1,
        originalGaussParameterTranslate g a 1] : PhysicalSpace) := rfl
  have hd : DifferentiableAt ℝ H (originalUpperAffineEval g x) :=
    ((originalNormalPhase_contDiff F n 1).differentiable (by simp)).differentiableAt
  have hder₀ : HasFDerivAt (originalUpperAffineEval g) (frameLinearMap (originalUpperLinearMatrix g)) x := by
    have he := funext (originalUpperAffineEval_eq_affinePoint g)
    rw [he]
    exact hasFDerivAt_affinePoint _ _ _
  have hder := (hd.hasFDerivAt.comp x hder₀).fderiv
  have hg₁ : fderiv ℝ (originalNormalPhase J n) x ![a 0,1,0] =
      fderiv ℝ H (originalUpperAffineEval g x) ![a 0 + g 0,1,0] := by
    rw [hp,hder,ContinuousLinearMap.comp_apply,gaussFrameLinear_direction]
  have hlinear (L : PhysicalSpace →L[ℝ] ℝ) (p : ℝ) :
      L ![p,1,0] = L ![0,1,0] + p * L ![1,0,0] := by
    have h : (![p,1,0] : PhysicalSpace) = ![0,1,0] + p • ![1,0,0] := by
      ext i
      fin_cases i <;> simp
    rw [h,map_add,map_smul,smul_eq_mul]
  rw [originalGaussParameterEquations_apply,originalGaussParameterEquations_apply]
  ext i
  fin_cases i
  · change originalNormalPhase J n x = H (originalUpperAffineEval g x)
    exact congrFun hp x
  · change fderiv ℝ (originalNormalPhase J n) x ![0,1,0] +
      a 0 * fderiv ℝ (originalNormalPhase J n) x ![1,0,0] =
      fderiv ℝ H (originalUpperAffineEval g x) ![0,1,0] +
        (a 0 + g 0) * fderiv ℝ H (originalUpperAffineEval g x) ![1,0,0]
    rw [← hlinear,← hlinear]
    exact hg₁

theorem originalGauss_frameField_centered_root {k m : ℕ} (F : CoefficientSpace k) (hm : 2 ≤ m)
    (c Y : (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ)
    (hc : ContDiffAt ℝ 2 c ![Y a,a 1])
    (hroot : ∀ᶠ v in 𝓝 (![Y a,a 1] : Fin 2 → ℝ),
      originalNormalPhase F (m-1) (originalNormalLift c v) = 0)
    (hslope : originalGaussCy c ![Y a,a 1] = a 0)
    (hk : originalNormalPhase F m (originalNormalLift c ![Y a,a 1]) ≠ 0)
    (hr : originalGaussR c ![Y a,a 1] ≠ 0) :
    let J := originalUpperCoefficientPullback F (originalGaussFrameField c Y a)
    (0 : Fin 2 → ℝ) ∈ originalGaussRegularRootSet J (m-1) 0 0 ∧
      (originalGaussRootJacobian (originalGaussPhaseSlice (originalNormalPhase J (m-1)) 0)
        0 0).det = -(originalNormalPhase F m (originalNormalLift c ![Y a,a 1]))^2 *
          originalGaussR c ![Y a,a 1] := by
  let g := originalGaussFrameField c Y a
  let J := originalUpperCoefficientPullback F g
  let C := originalGaussGraphPullback g c
  let v : Fin 2 → ℝ := ![Y a,a 1]
  have hbase : originalGaussGraphBaseChange g 0 = v := originalGaussFrameField_base_zero c Y a
  have hc0 : ContDiffAt ℝ 2 C (0 : Fin 2 → ℝ) :=
    originalGaussGraphPullback_contDiffAt g c 0 2 (hbase.symm ▸ hc)
  have hzero : C 0 = 0 := originalGaussFrameField_pullback_value_zero c Y a
  have hCroot : ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ),
      originalNormalPhase J (m-1) (originalNormalLift C w) = 0 :=
    originalGaussFrameField_normal_root_germ F c Y a (m-1) (by omega) hroot
  have hκ0 : originalNormalPhase J (m-1+1) (originalNormalLift C 0) =
      originalNormalPhase F m (originalNormalLift c v) := by
    rw [show m-1+1=m by omega, originalGaussFrameField_pullback_lift_zero]
    exact originalGaussFrameField_normal_at_origin F c Y a m (by omega)
  have hCy : originalGaussCy C 0 = 0 := by
    rw [originalGaussGraphPullback_Cy c g 0 (hbase.symm ▸ hc.differentiableAt (by norm_num)),
      hbase,hslope]
    change a 0 - a 0 = 0
    ring
  have hR : originalGaussR C 0 = originalGaussR c v := by
    rw [originalGaussGraphPullback_R c g 0 (hbase.symm ▸ hc),hbase]
  have hbase0 : (![0,0] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [← hbase0] at hc0 hCroot hκ0 hCy hR hzero
  have hpoint : (![C ![0,0],0] : Fin 2 → ℝ) = 0 := by
    rw [hzero]
    exact hbase0
  have hΦ : ContDiffAt ℝ 2 (originalNormalPhase J (m-1)) ![C ![0,0],0,0] :=
    (originalNormalPhase_contDiff J (m-1) 2).contDiffAt
  change (0 : Fin 2 → ℝ) ∈ originalGaussRegularRootSet J (m-1) 0 0 ∧ _
  have hcyp : (fderiv ℝ C (![0,0] : Fin 2 → ℝ)) ![1,0] = 0 := hCy
  have hrp : (fderiv ℝ (fun w => (fderiv ℝ C w) ![1,0]) (![0,0] : Fin 2 → ℝ)) ![1,0] =
      originalGaussR c v := hR
  have hκp : originalNormalPhase J (m-1+1) ![C ![0,0],0,0] =
      originalNormalPhase F m (originalNormalLift c v) := hκ0
  constructor
  · have hreg := originalNormal_graph_mem_regular_roots J (m-1) C 0 0 hc0 hCroot
      (hκp.symm ▸ hk) (hrp.symm ▸ hr)
    simpa only [hpoint,hcyp] using hreg
  · have heb := originalNormal_graph_gauss_jacobian_det (originalNormalPhase J (m-1)) C 0 0
      hΦ hc0 hCroot
    rw [hcyp,hpoint,originalNormalPhase_dx,hκp,hrp] at heb
    exact heb

end PaperI
