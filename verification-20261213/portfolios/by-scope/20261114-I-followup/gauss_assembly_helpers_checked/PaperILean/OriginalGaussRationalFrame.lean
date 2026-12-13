import PaperILean.OriginalGaussAnchoredContinuation
import PaperILean.OriginalNormalJetCalculus

/-! Formula for the exact normalized frame from the actual lifted point.
The rational expression uses all parent coefficients through the normal
equations. Used to transport scalar windows and to encode selected lifts. -/
noncomputable section
namespace PaperI
open Filter Set
open scoped Topology

def originalGaussNormalGradient (G : PhysicalSpace → ℝ)
    (x : PhysicalSpace) (u : OriginalGaussPlane) : ℝ :=
  - fderiv ℝ G x ![0,u 0,u 1] / fderiv ℝ G x ![1,0,0]

def originalGaussNormalHessian (G : PhysicalSpace → ℝ)
    (x : PhysicalSpace) (u w : OriginalGaussPlane) : ℝ :=
  - fderiv ℝ (fderiv ℝ G) x
    ![originalGaussNormalGradient G x w,w 0,w 1]
    ![originalGaussNormalGradient G x u,u 0,u 1] / fderiv ℝ G x ![1,0,0]

theorem originalGaussNormalGradient_eq (G : PhysicalSpace → ℝ)
    (c : OriginalGaussPlane → ℝ) (v u : OriginalGaussPlane)
    (hG : DifferentiableAt ℝ G (originalNormalLift c v))
    (hc : DifferentiableAt ℝ c v)
    (hroot : ∀ᶠ w in 𝓝 v, G (originalNormalLift c w) = 0)
    (hκ : fderiv ℝ G (originalNormalLift c v) ![1,0,0] ≠ 0) :
    originalGaussNormalGradient G (originalNormalLift c v) u = fderiv ℝ c v u := by
  unfold originalGaussNormalGradient
  symm
  apply (eq_div_iff hκ).mpr
  linarith only [originalNormal_root_first_equation G c v u hG hc hroot]

theorem originalGaussNormalHessian_eq (G : PhysicalSpace → ℝ)
    (c : OriginalGaussPlane → ℝ) (v u w : OriginalGaussPlane)
    (hG : ContDiffAt ℝ 2 G (originalNormalLift c v))
    (hc : ContDiffAt ℝ 2 c v)
    (hroot : ∀ᶠ z in 𝓝 v, G (originalNormalLift c z) = 0)
    (hκ : fderiv ℝ G (originalNormalLift c v) ![1,0,0] ≠ 0) :
    originalGaussNormalHessian G (originalNormalLift c v) u w =
      fderiv ℝ (fderiv ℝ c) v w u := by
  have he := originalGaussNormalGradient_eq G c v
    (hG := hG.differentiableAt (by norm_num))
    (hc := hc.differentiableAt (by norm_num)) (hroot := hroot) (hκ := hκ)
  unfold originalGaussNormalHessian
  rw [he w,he u, ← originalNormalLiftLinear_apply c v w, ← originalNormalLiftLinear_apply c v u]
  symm
  apply (eq_div_iff hκ).mpr
  linarith only [originalNormal_root_second_identity G c v u w hG hc hroot]

def originalGaussLiftFrame {k n : ℕ} (F : CoefficientSpace k)
    (a w : OriginalGaussPlane) : Fin 6 → ℝ :=
  let x : PhysicalSpace := ![w 0,w 1,a 1]
  let G := originalNormalPhase F n
  let r := originalGaussNormalHessian G x ![1,0] ![1,0]
  let b := originalGaussNormalHessian G x ![1,0] ![0,1]
  originalGaussNormalFrame (a 0) (a 1) (w 0) (w 1) (originalGaussNormalGradient G x ![0,1]) (-b / r)

theorem originalGaussLiftFrame_eq {k n : ℕ} (F : CoefficientSpace k)
    (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane)
    (hc : ContDiffAt ℝ 2 c ![Y a,a 1])
    (hroot : ∀ᶠ v in 𝓝 (![Y a,a 1] : OriginalGaussPlane),
      originalNormalPhase F n (originalNormalLift c v) = 0)
    (hκ : originalNormalPhase F (n+1) (originalNormalLift c ![Y a,a 1]) ≠ 0) :
    originalGaussLiftFrame (n := n) F a ![c ![Y a,a 1],Y a] =
      originalGaussFrameField c Y a := by
  let v : OriginalGaussPlane := ![Y a,a 1]
  let G := originalNormalPhase F n
  have hk : fderiv ℝ G (originalNormalLift c v) ![1,0,0] ≠ 0 := by
    rw [originalNormalPhase_dx]
    exact hκ
  have hg : ContDiffAt ℝ 2 G (originalNormalLift c v) :=
    (originalNormalPhase_contDiff F n 2).contDiffAt
  have hGrad := originalGaussNormalGradient_eq G c v ![0,1] (hg.differentiableAt (by norm_num))
    (hc.differentiableAt (by norm_num)) hroot hk
  have hHess u w := originalGaussNormalHessian_eq G c v u w hg hc hroot hk
  have hd := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd' := (hd.clm_apply (hasFDerivAt_const (![1,0] : OriginalGaussPlane) v)).fderiv
  have hR : fderiv ℝ (fderiv ℝ c) v ![1,0] ![1,0] = originalGaussR c v := by
    unfold originalGaussR originalGaussCy
    rw [hd']
    simp [v]
  have hS : fderiv ℝ (fderiv ℝ c) v ![0,1] ![1,0] = originalGaussS c v := by
    unfold originalGaussS originalGaussCy
    rw [hd']
    simp [v]
  change originalGaussNormalFrame _ _ _ _
    (originalGaussNormalGradient G (originalNormalLift c v) ![0,1])
    (-originalGaussNormalHessian G (originalNormalLift c v) ![1,0] ![0,1] /
      originalGaussNormalHessian G (originalNormalLift c v) ![1,0] ![1,0]) = _
  rw [hGrad,hHess,hHess,hR,hS]
  rfl

end PaperI
