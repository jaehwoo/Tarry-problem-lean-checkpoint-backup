import PaperILean.StrongAtlasActualVariations

/-! Actual parameter variation for Gauss coefficients. Normal derivatives of
every parent order are retained and the external Gauss point is held fixed. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Topology

abbrev yDirection : Tangent := Pi.single 0 1

def physicalGaussParameter (Y : Tangent → ℝ) (a : Tangent) : Tangent :=
  ![Y a,a 1]

def sectionGaussY {E : Type} (Y : E × Tangent → ℝ) (F : E) (a : Tangent) : Tangent :=
  ![Y (F,a), a 1]

def graphDy {E : Type} (C : E × Tangent → ℝ) (F : E) (v : Tangent) : ℝ :=
  fderiv ℝ (fun w => C (F,w)) v yDirection

theorem joint_direction_eq (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X × Tangent → ℝ) (F R : X) (v : Tangent) (hS : DifferentiableAt ℝ S (F,v)) :
    fderiv ℝ (fun P => S (P,v)) F R = fderiv ℝ S (F,v) (R,0) := by
  let L : X →L[ℝ] X × Tangent := ContinuousLinearMap.inl ℝ X Tangent
  have hL : HasFDerivAt (fun P : X => (P,v)) L F := by
    convert (L.hasFDerivAt.add_const (0,v)) using 1
    funext P
    exact Prod.ext (add_zero P).symm (zero_add v).symm
  exact congrArg (fun D : X →L[ℝ] ℝ => D R) (hS.hasFDerivAt.comp F hL).fderiv

theorem joint_spatialDirection_eq (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X × Tangent → ℝ) (F : X) (v e : Tangent)
    (hS : DifferentiableAt ℝ S (F,v)) :
    fderiv ℝ (fun u => S (F,u)) v e = fderiv ℝ S (F,v) (0,e) := by
  let L : Tangent →L[ℝ] X × Tangent := ContinuousLinearMap.inr ℝ X Tangent
  have hL : HasFDerivAt (fun u : Tangent => (F,u)) L v := by
    convert (L.hasFDerivAt.const_add (F,0)) using 1
    funext u
    exact Prod.ext (add_zero F).symm (zero_add u).symm
  exact congrArg (fun D : Tangent →L[ℝ] ℝ => D e) (hS.hasFDerivAt.comp v hL).fderiv

section Joint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graphDy_contDiffAt (C : E × Tangent → ℝ) (F : E) (v : Tangent)
    (hC : ContDiffAt ℝ 2 C (F,v)) :
    ContDiffAt ℝ 1 (fun q : E × Tangent => graphDy C q.1 q.2) (F,v) := by
  have hc := hC.fderiv_right (m := 1) (by norm_num)
  have hfn : ContDiffAt ℝ 1 (fun q : E × Tangent => fderiv ℝ C q (0,yDirection)) (F,v) :=
    hc.clm_apply contDiffAt_const
  apply hfn.congr_of_eventuallyEq
  obtain ⟨U,hU,hb,hCU⟩ := hC.contDiffOn' (m := (1 : WithTop ℕ∞)) (by norm_num) (by simp)
  have hCU' : ContDiffOn ℝ 1 C U := by simpa using hCU
  filter_upwards [hU.eventually_mem hb] with q hq
  rcases q with ⟨P,w⟩
  exact joint_spatialDirection_eq E C P w yDirection
    ((hCU'.contDiffAt (hU.mem_nhds hq)).differentiableAt le_rfl)

theorem graphDy_parameter_direction (C : E × Tangent → ℝ) (F R : E) (v : Tangent)
    (hC : ContDiffAt ℝ 2 C (F,v)) :
    fderiv ℝ (fun P => graphDy C P v) F R =
      fderiv ℝ (fun w => fderiv ℝ (fun P => C (P,w)) F R) v yDirection := by
  have h := fderiv_parameter_spatialTensor C F R v 1 (fun _ => yDirection) (by
    exact hC)
  simpa only [graphDy, iteratedFDeriv_one_apply] using h

/-- At the fixed selected Gauss point, the tangential displacement in the
coefficient direction is the negative horizontal derivative of the graph
variation divided by the true tangential curvature. -/
theorem gaussY_fixed_direction (C Y : E × Tangent → ℝ) (F R : E) (a : Tangent)
    (hC : ContDiffAt ℝ 2 C (F,sectionGaussY Y F a))
    (hY : DifferentiableAt ℝ (fun P => Y (P,a)) F)
    (hRoot : ∀ᶠ P in 𝓝 F, graphDy C P (sectionGaussY Y P a) = a 0)
    (hPivot : fderiv ℝ (graphDy C F) (sectionGaussY Y F a) yDirection ≠ 0) :
    fderiv ℝ (fun P => Y (P,a)) F R =
      -fderiv ℝ (fun w => fderiv ℝ (fun P => C (P,w)) F R)
        (sectionGaussY Y F a) yDirection /
        fderiv ℝ (graphDy C F) (sectionGaussY Y F a) yDirection := by
  let v := sectionGaussY Y F a
  let V := fun P => sectionGaussY Y P a
  let f := fun q : E × Tangent => graphDy C q.1 q.2
  let d := fderiv ℝ (fun P => Y (P,a)) F
  let e := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) yDirection
  have hEq (P : E) : V P = e (Y (P,a)) + ![0,a 1] := by
    ext i
    fin_cases i <;> simp [V,sectionGaussY,e, yDirection]
  have hV : HasFDerivAt V (e.comp d) F := by
    rw [funext hEq]
    exact (e.hasFDerivAt.comp F hY.hasFDerivAt).add_const (![0,a 1] : Tangent)
  have hNear : (f ∘ fun P => (P,V P)) =ᶠ[𝓝 F] fun _ => a 0 := hRoot
  have hJ : DifferentiableAt ℝ f (F,v) := (graphDy_contDiffAt C F v hC).differentiableAt le_rfl
  have hDeriv := (hJ.hasFDerivAt.comp F ((hasFDerivAt_id F).prodMk hV)).fderiv
  have hq : (fderiv ℝ (f ∘ fun P => (P,V P)) F) R =
      fderiv ℝ f (F,v) (R,e (d R)) :=
    congrArg (fun D : E →L[ℝ] ℝ => D R) hDeriv
  rw [hNear.fderiv_eq,fderiv_const] at hq
  change 0 = fderiv ℝ f (F,v) (R, e (d R)) at hq
  have hs : (R,e (d R)) = (R,0) + d R • ((0 : E), yDirection) := by
    simp [e]
  rw [hs,map_add,map_smul,smul_eq_mul] at hq
  have hL := graphDy_parameter_direction C F R v hC
  change fderiv ℝ (fun P => f (P,v)) F R = _ at hL
  rw [joint_direction_eq E f F R v hJ] at hL
  rw [hL,← joint_spatialDirection_eq E f F v yDirection hJ] at hq
  apply (eq_div_iff hPivot).mpr
  change d R * fderiv ℝ (graphDy C F) v yDirection =
    -fderiv ℝ (fun w => fderiv ℝ (fun P => C (P,w)) F R) v yDirection
  linarith only [hq]

/-- Joint chain rule at the actual moving Gauss inverse. Each scalar retains
both its coefficient/normal variation and the physical y variation. -/
theorem scalar_fixed_gauss_direction (S Y : E × Tangent → ℝ) (F R : E) (a : Tangent)
    (hS : DifferentiableAt ℝ S (F,sectionGaussY Y F a))
    (hY : DifferentiableAt ℝ (fun P => Y (P,a)) F) :
    fderiv ℝ (fun P => S (P,sectionGaussY Y P a)) F R =
      fderiv ℝ (fun P => S (P,sectionGaussY Y F a)) F R +
      fderiv ℝ (fun w => S (F,w)) (sectionGaussY Y F a) yDirection *
        fderiv ℝ (fun P => Y (P,a)) F R := by
  let v := sectionGaussY Y F a
  let V := fun P => sectionGaussY Y P a
  let d := fderiv ℝ (fun P => Y (P,a)) F
  let e := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) yDirection
  have hEq (P : E) : V P = e (Y (P,a)) + ![0,a 1] := by
    ext i
    fin_cases i <;> simp [V,sectionGaussY,e, yDirection]
  have hV : HasFDerivAt V (e.comp d) F := by
    rw [funext hEq]
    exact (e.hasFDerivAt.comp F hY.hasFDerivAt).add_const (![0,a 1] : Tangent)
  have hDeriv : fderiv ℝ (S ∘ fun P => (P,V P)) F =
      (fderiv ℝ S (F,v)).comp ((ContinuousLinearMap.id ℝ E).prod (e.comp d)) :=
    (hS.hasFDerivAt.comp F ((hasFDerivAt_id F).prodMk hV)).fderiv
  change fderiv ℝ (S ∘ fun P => (P,V P)) F R = _
  rw [hDeriv]
  change fderiv ℝ S (F,v) (R,e (d R)) = _
  have hs : (R,e (d R)) = (R,0) + d R • ((0 : E), yDirection) := by
    simp [e]
  rw [hs,map_add,map_smul,smul_eq_mul,← joint_direction_eq E S F R v hS,
    ← joint_spatialDirection_eq E S F v yDirection hS, mul_comm (d R)]
end Joint

/-- The original selected normal root has order n=m−1. The variation is
computed from that exact order's equation and the actual normal pivot. -/
theorem directionGraph_eq_normal_neg_div (D n : ℕ) (Γ : CoefficientParameters D → ℝ)
    (Ω : Set (CoefficientParameters D)) (hΩ : IsOpen Ω)
    (hRoot : ∀ p ∈ Ω, normalAtParameter D p n (Γ p) = 0)
    (hPivot : ∀ p ∈ Ω, normalAtParameter D p (n+1) (Γ p) ≠ 0)
    (hn : 1 ≤ n) (F R : FullCoefficients D) (v : Tangent)
    (hF : (dropConstant D F,v) ∈ Ω) (hΓ : ContDiffAt ℝ 1 Γ (dropConstant D F,v)) :
    directionGraph D Γ F R v =
      -(normalValue D R n ![graphSection D Γ F v,v 0,v 1]) /
        normalValue D F (n+1) ![graphSection D Γ F v,v 0,v 1] := by
  have hdrop : ContinuousAt (dropConstant D) F := by
    apply continuousAt_pi.mpr
    intro i
    exact (continuous_apply i.val).continuousAt
  have hNear : ∀ᶠ P in 𝓝 F, (dropConstant D P,v) ∈ Ω :=
    (hdrop.prodMk continuousAt_const) (hΩ.mem_nhds hF)
  have hZero : (fun P => scalarInSeed D id Γ P n v) =ᶠ[𝓝 F]
      (fun _ : FullCoefficients D => (0 : ℝ)) := by
    filter_upwards [hNear] with P hP
    have h := hRoot _ hP
    unfold normalAtParameter at h
    simp only [Prod.fst,Prod.snd] at h
    rw [normalValue_zeroInsert_drop D P n (by omega)] at h
    exact h
  have h := scalarInSeed_direction D n Γ id F R v hΓ
  rw [hZero.fderiv_eq, fderiv_const] at h
  change 0 = _ at h
  have hp : normalValue D F (n+1) ![graphSection D Γ F v,v 0,v 1] ≠ 0 := by
    have h' := hPivot _ hF
    unfold normalAtParameter at h'
    simp only [Prod.fst,Prod.snd] at h'
    rw [normalValue_zeroInsert_drop D F _ (by omega)] at h'
    exact h'
  change 0 = normalValue D R n ![graphSection D Γ F v,v 0,v 1] +
    normalValue D F (n+1) ![graphSection D Γ F v,v 0,v 1] * directionGraph D Γ F R v at h
  exact (eq_div_iff hp).mpr (by linear_combination -h)

end PaperI.GaussAtlas
