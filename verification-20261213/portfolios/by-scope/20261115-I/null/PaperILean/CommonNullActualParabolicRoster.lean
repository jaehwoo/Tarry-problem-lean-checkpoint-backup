import PaperILean.CommonNullOriginalParentGradient
import PaperILean.CommonNullParabolicParent
import PaperILean.CommonNullJointPhysical

/-! The literal full parent and selected root supply every prepared scalar
on the original cap/collar rectangle. The parent constant is determined by
one seed midpoint, before any label or prepared point is selected. -/

namespace PaperI.CommonNullAssignment

open Set
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.ParabolicCollar PaperI.Preparation PaperI.ShortProjectionCaps
open PaperII.QuarticConnection (tangentFrame)

noncomputable section

def parabolicScalarBudgets (k : ℕ) (U L B : ℝ) : NullReadoutIndex k → ℝ :=
  Sum.elim (fun _ => nullOriginalNormalBudget k*U) ![4*U*L,U,B]

theorem parabolicScalarBudgets_nonnegative {k : ℕ} {U L B : ℝ}
    (hU : 0≤U) (hL : 0≤L) (hB : 0≤B) : ∀ i,0≤parabolicScalarBudgets k U L B i := by
  rintro (i | i)
  · exact mul_nonneg (nullOriginalNormalBudget_pos k).le hU
  · fin_cases i
    · change 0≤4*U*L
      positivity
    · exact hU
    · exact hB

theorem physical_horizontal_readout {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) : derivX f p = fderiv ℝ f p (1,0) := by
  have h : HasDerivAt (fun y => (y,p.2)) ((1,0) : Plane) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq p.1 h (by cases p; rfl)).deriv

theorem actual_parabolic_scalar_budgets {k : ℕ} (hk : 1≤k) (F : CoefficientSpace k)
    {c d v : Plane → ℝ} {γ : ℝ → Plane} {E : Set Plane} {a b w L U B : ℝ}
    {A ν : ℝ → ℝ} (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E)
    (hNorm : ∀ q∈E,coefficientEuclideanNorm
      (originalUpperCoefficientPullback F (tangentFrame c d q))≤U)
    (hCurv : ∀ q∈E,|derivX (derivX c) q|≤B)
    (hab : a<b) (hw : 0<w) (hLen : b-a≤L) (hWL : w≤L) (hU : 0≤U)
    (hγ : MapsTo γ (Ioo a b) E)
    (hseed : ∀ r∈Ioo a b,HasDerivAt (fun s => (γ s).1) (A r) r ∧
      HasDerivAt (fun s => (γ s).2) (ν r) r ∧ A r-d (γ r)*ν r=1 ∧ |ν r|≤1)
    (hin : ∀ x∈fluxRectangle a b w,collarPoint γ d v x∈E)
    (hδ : ∀ x∈fluxRectangle a b w,
      |d (γ (x 0))+v (γ (x 0))*(x 1)-d (collarPoint γ d v x)|≤1) :
    let scalar := nullScalarRoster F c (nullNormalScalar F c 0 (γ ((a+b)/2)))
    (∀ i x, x∈fluxRectangle a b w →
      |scalar i (collarPoint γ d v x)|≤parabolicScalarBudgets k U L B i) ∧
    ∀ q∈Ioo a b ×ˢ Ioo (-w) w,
      |derivY (scalar (Sum.inr 0) ∘ parabolicEval γ d v) q|≤2*U := by
  intro scalar
  have hp (p : Plane) (hp : p∈E) : DifferentiableAt ℝ (nullNormalScalar F c 0) p ∧
      |fderiv ℝ (nullNormalScalar F c 0) p (1,0)|≤U ∧
      |fderiv ℝ (nullNormalScalar F c 0) p (d p,1)|≤U := by
    refine ⟨((nullNormalScalar_contDiffOn F hc 0).contDiffAt (hE.mem_nhds hp)).differentiableAt (by simp),?_⟩
    exact nullOriginalParent_gradient_bound hk F
      ((hc.contDiffAt (hE.mem_nhds hp)).differentiableAt (by simp)) (hNorm p hp)
  have hContain (s : ℝ) (hs : s∈Ioo a b) :
      MapsTo (fun t => collarPoint γ d v ![s,t]) (Ioo (-w) w) E :=
    fun t ht => hin ![s,t] ⟨hs,ht⟩
  have hDefect (s : ℝ) (hs : s∈Ioo a b) (t : ℝ) (ht : t∈Ioo (-w) w) :
      |d (γ s)+v (γ s)*t-d (collarPoint γ d v ![s,t])|≤1 := hδ ![s,t] ⟨hs,ht⟩
  have hOsc := parabolic_parent_amplitude hab hw hLen hWL hU hγ hseed hContain hDefect hp
  refine ⟨?_,?_⟩
  · intro i x hx
    let p := collarPoint γ d v x
    have hpE : p∈E := hin x hx
    rcases i with i | i
    · exact nullNormalScalar_bound_of_refocused F c i p (tangentFrame c d p) rfl rfl rfl hU (hNorm p hpE)
    · fin_cases i
      · have he : (![x 0,x 1] : Coordinates) = x := by ext i; fin_cases i <;> rfl
        simpa only [he] using hOsc (x 0) hx.1 (x 1) hx.2
      · change |derivX (nullNormalScalar F c 0) p|≤U
        rw [physical_horizontal_readout (hp p hpE).1]
        exact (hp p hpE).2.1
      · exact hCurv p hpE
  · intro q hq
    have hP := hp _ (hin ![q.1,q.2] hq)
    exact parabolic_parent_transverse_bound hP.1 hP.2.1 hP.2.2 (hδ ![q.1,q.2] hq)

theorem original_box_parabolic_defect_le_one {P m δ M : ℝ} {C Cf : ℕ} {E : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ} {p : Plane}
    (box : CertifiedBox P δ M C Cf E d v frame p) (hP : 2≤P) (hm : 1≤m) (hδ : 0≤δ)
    (hSmall : P^C*δ*(2*m)≤Real.log 2) (hSmall₃ : P^C*δ*m^3≤1/16)
    (hM : 4*m<M) {t : ℝ} (ht : |t|≤m) :
    |d p+v p*t-d (p.1+d p*t+v p*t^2/2,p.2+t)|≤1 := by
  let A := P^C*δ
  have hA : 0≤A := by dsimp [A]; positivity
  have hSmall' : A*m^3≤1/16 := hSmall₃
  have h₃ : A*|t|^3≤1/16 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) ht 3) hA).trans hSmall₃
  have h₂ : A*|t|^2≤1/16 := (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (pow_le_pow_right₀ hm (by omega : 2≤3))) hA).trans hSmall₃
  have hA₁ : A≤1 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hm (n:=3)) hA
    linarith only [h,hSmall']
  have h₄ : A^2*|t|^3≤1/16 := by
    have h := mul_le_mul_of_nonneg_right hA₁ (show 0≤A*|t|^3 by positivity)
    rw [one_mul,← mul_assoc,← pow_two] at h
    exact h.trans h₃
  have h := (buffered_parabolic_slope_defect box hP hm hδ hSmall hSmall₃ hM ht).2
  change _ ≤ A*|t|^2+A^2*|t|^3 at h
  exact h.trans (by linarith only [h₂,h₄])

end

end PaperI.CommonNullAssignment
