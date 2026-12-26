import QDegree
import QArea

noncomputable section
namespace PaperII.Chart
open PaperII.Regular PaperI Area

def system (p : Fin 6 → MvPolynomial (Fin 6) ℝ) (v : Arg) : Arg :=
  fun i => MvPolynomial.eval v (p i)

/-- The external isolated-root bound invoked in S516–517. It is only required for
six real equations of total degree at most eight and finite families of regular
zeros. No restriction on any singular components of the zero set is made. -/
def BezoutSix (N : ℕ) : Prop :=
  ∀ (p : Fin 6 → MvPolynomial (Fin 6) ℝ), (∀ i, (p i).totalDegree ≤ 8) →
    ∀ (ι : Type) [Fintype ι] (g : ι → Arg), Function.Injective g →
      (∀ i, system p (g i) = 0) → (∀ i, detAt (system p) (g i) ≠ 0) →
      Fintype.card ι ≤ N

theorem clear_det {f : Arg → Arg} (hf : ContDiff ℝ 1 f) {x y : Arg} (e : f x = y) :
    detAt (fun v => den v ^ 3 • (f v - y)) x = (den x ^ 3) ^ 6 * detAt f x := by
  have hd : ContDiff ℝ 1 den := by unfold den D; fun_prop
  have h₁ := ((hd.pow 3).differentiable le_rfl x).hasFDerivAt
  have h₂ := ((hf.differentiable le_rfl x).hasFDerivAt.sub_const y)
  have h := h₁.smul h₂
  have hz (c : Arg →L[ℝ] ℝ) : c.smulRight (0 : Arg) = 0 := by ext; simp [ContinuousLinearMap.smulRight_apply]
  simp only [e,sub_self,hz,add_zero] at h
  unfold detAt
  rw [h.fderiv]
  change LinearMap.det (den x ^ 3 • (fderiv ℝ f x).toLinearMap) = _
  rw [LinearMap.det_smul,Module.finrank_pi,Fintype.card_fin]

def sixMap (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (rows : Fin 6 ↪ Out)
    (v : Arg) : Arg := fun i => patchState F A E U v (rows i)

theorem six_fibers {N : ℕ} (hb : BezoutSix N) (F : Jet) (A : Frame) (E : Sides)
    (U : rotationGroup3) (rows : Fin 6 ↪ Out) (hf : ContDiff ℝ 1 (sixMap F A E U rows)) :
    FiberBound (sixMap F A E U rows) N := by
  intro y ι _ g gi gy gn
  obtain ⟨p,hp,he,-⟩ := cleared_fiber F A E U rows y
  have e : system p = fun v => den v ^ 3 • (sixMap F A E U rows v - y) := by
    funext v i
    exact he v i
  refine hb p hp ι g gi ?_ ?_
  · intro i
    rw [e]
    simp [gy]
  · intro i
    rw [e,clear_det hf (gy i)]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (den_pos _).ne')) (gn i)

#print axioms clear_det
#print axioms six_fibers
