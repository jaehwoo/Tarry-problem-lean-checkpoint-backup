import PaperILean.RankEntryTangentComparison
import PaperILean.RankEntryModelShift
import PaperILean.OriginalModelBoxAdmissibility

/-! Center the actual spatial sheet by the two tangent derivatives at its
own actual root. The resulting upper-affine map uses the original rows. -/

namespace PaperI.RankEntryNormalizeGraph

open Set Metric Filter RankEntryActualAxis RankEntryTangentComparison RankEntryModelShift
open scoped Topology

noncomputable def toPair : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap

theorem toPair_apply (p : Fin 2 → ℝ) : toPair p = (p 0,p 1) := rfl

noncomputable def uncentered (u : ℝ) (c : ℝ × ℝ → ℝ) (p : Fin 2 → ℝ) : ℝ := u + c (toPair p)

noncomputable def centered (u a b : ℝ) (c : ℝ × ℝ → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  uncentered u c p - u - a*p 0 - b*p 1

theorem actual_surface_normalization {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (hn : 1 ≤ n) {u s : ℝ} (hs : 0 < s) (c : ℝ × ℝ → ℝ)
    (hc0 : c 0=0) (hc : ContDiffOn ℝ ⊤ c (ball 0 s))
    (hroot : ∀ p ∈ ball (0 : ℝ × ℝ) s, originalNormalPhase F n ![u+c p,p.1,p.2]=0)
    (hp : originalNormalPhase F (n+1) (axis u) ≠ 0) :
    let a := tangentSlope F n u eY
    let b := tangentSlope F n u eZ
    let g := normalFrame u a b
    let d := centered u a b c
    d 0 = 0 ∧ fderiv ℝ d 0 = 0 ∧
      ∀ p : Fin 2 → ℝ, toPair p ∈ ball (0 : ℝ × ℝ) s →
        originalNormalPhase (originalUpperCoefficientPullback F g) n ![d p,p 0,p 1]=0 ∧
        originalNormalPhase (originalUpperCoefficientPullback F g) (n+1) ![d p,p 0,p 1] =
          originalNormalPhase F (n+1) ![u+c (toPair p),p 0,p 1] := by
  dsimp only
  let a := tangentSlope F n u eY
  let b := tangentSlope F n u eZ
  let g := normalFrame u a b
  let d := centered u a b c
  let h := uncentered u c
  let Z := toPair ⁻¹' ball (0 : ℝ × ℝ) s
  have hZ : IsOpen Z := isOpen_ball.preimage toPair.continuous
  have hZ0 : (0 : Fin 2 → ℝ) ∈ Z := by
    change toPair 0 ∈ ball (0 : ℝ × ℝ) s
    rw [map_zero]
    exact mem_ball_self hs
  have hdiff : ContDiffAt ℝ ⊤ h 0 := by
    have hc' : ContDiffOn ℝ ⊤ (c ∘ toPair) Z := hc.comp_continuousLinearMap toPair
    exact (contDiffOn_const.add hc').contDiffAt (hZ.mem_nhds hZ0)
  have hh0 : h 0 = u := by simp [h,uncentered,hc0]
  have hLift : originalNormalLift h (0 : Fin 2 → ℝ) = axis u := by
    change (![h 0,0,0] : PhysicalSpace) = axis u
    rw [hh0]
    rfl
  have hE : ∀ᶠ p : Fin 2 → ℝ in 𝓝 0, originalNormalPhase F n (originalNormalLift h p) = 0 := by
    filter_upwards [hZ.mem_nhds hZ0] with p hp'
    simpa [originalNormalLift,h,uncentered,toPair_apply] using hroot (toPair p) hp'
  have heq (w : Fin 2 → ℝ) :
      (fderiv ℝ h 0) w * originalNormalPhase F (n+1) (axis u) +
        (fderiv ℝ (originalNormalPhase F n) (axis u)) ![0,w 0,w 1]=0 := by
    have hh := originalNormal_root_first_equation (originalNormalPhase F n) h 0 w
      ((originalNormalPhase_contDiff F n 1).differentiable (by norm_num)).differentiableAt
      (hdiff.differentiableAt (by simp)) hE
    rw [hLift] at hh
    rw [←actual_pivot_eq_partial]
    exact hh
  have hYA : (fderiv ℝ h 0) ![1,0] = a := by
    have ha := heq ![1,0]
    change (fderiv ℝ h 0) ![1,0] * originalNormalPhase F (n+1) (axis u) +
      (fderiv ℝ (originalNormalPhase F n) (axis u)) eY = 0 at ha
    unfold a tangentSlope
    apply (eq_div_iff hp).mpr
    linarith
  have hZB : (fderiv ℝ h 0) ![0,1] = b := by
    have hb := heq ![0,1]
    change (fderiv ℝ h 0) ![0,1] * originalNormalPhase F (n+1) (axis u) +
      (fderiv ℝ (originalNormalPhase F n) (axis u)) eZ = 0 at hb
    unfold b tangentSlope
    apply (eq_div_iff hp).mpr
    linarith
  have hHD (w : Fin 2 → ℝ) : (fderiv ℝ h 0) w = a*w 0+b*w 1 := by
    have hw : w = w 0 • (![1,0] : Fin 2 → ℝ) + w 1 • ![0,1] := by
      ext i
      fin_cases i <;> simp
    calc
      _ = (fderiv ℝ h 0) (w 0 • (![1,0] : Fin 2 → ℝ) + w 1 • ![0,1]) := congrArg _ hw
      _ = _ := by rw [map_add,map_smul,map_smul,hYA,hZB]; simp [smul_eq_mul,mul_comm]
  have hd' : HasFDerivAt d (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (0 : Fin 2 → ℝ) := by
    let py : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    let pz : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
    have ha' : HasFDerivAt (fun w : Fin 2 → ℝ => a*w 0) (a • py) 0 := by
      simpa [py,smul_eq_mul] using ((a • py).hasFDerivAt (x:=0))
    have hb' : HasFDerivAt (fun w : Fin 2 → ℝ => b*w 1) (b • pz) 0 := by
      simpa [pz,smul_eq_mul] using ((b • pz).hasFDerivAt (x:=0))
    have h' := (((hdiff.differentiableAt (by simp)).hasFDerivAt.sub_const u).sub ha').sub hb'
    convert h' using 1
    ext w
    simp [hHD,py,pz,smul_eq_mul]
  refine ⟨by simp [d,centered,uncentered,hc0],hd'.fderiv,?_⟩
  intro p hp'
  have he : originalUpperAffineEval g ![d p,p 0,p 1] = ![u+c (toPair p),p 0,p 1] := by
    ext i
    fin_cases i <;> simp [g,d,centered,uncentered,normalFrame,originalUpperAffineEval]
    ring
  rw [originalUpperCoefficientPullback_normal _ _ _ hn,originalUpperCoefficientPullback_normal _ _ _ (by omega),he]
  refine ⟨?_,rfl⟩
  simpa [toPair_apply] using hroot (toPair p) hp'

end PaperI.RankEntryNormalizeGraph
