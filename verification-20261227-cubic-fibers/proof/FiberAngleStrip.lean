import FiberAngle

/-! S645–671. Pull back nonsingular fibers on a closed lifted period to
two centered half-angle charts. Each endpoint is covered, even when the
two endpoints have the same image. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Set
variable {d : ℕ}

private def toAngleChart (i : Fin d) (τ c : ℝ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  if j = i then Real.tan ((x i - c) * τ / 2) / τ else x j

private theorem angle_cancel (i : Fin d) {τ : ℝ} (ht : 0 < τ) (c : ℝ) (x : Fin d → ℝ) :
    (angleChart i τ c x i - c) * τ / 2 = Real.arctan (τ * x i) := by
  rw [angleChart_self, add_sub_cancel_left, div_mul_cancel₀ _ ht.ne', mul_div_cancel_left₀ _ two_ne_zero]

private theorem toAngle_left (i : Fin d) {τ : ℝ} (ht : 0 < τ) (c : ℝ) :
    toAngleChart i τ c ∘ angleChart i τ c = id := by
  funext x j
  by_cases h : j = i
  · subst j
    simp only [Function.comp_apply, toAngleChart, ite_true, angle_cancel i ht, Real.tan_arctan,
      mul_div_cancel_left₀ _ ht.ne', id_eq]
  · simp only [Function.comp_apply, toAngleChart, if_neg h, angleChart_ne h, id_eq]

private theorem toAngle_right (i : Fin d) {τ : ℝ} (ht : 0 < τ) (c : ℝ) (q : Fin d → ℝ)
    (lo : -(Real.pi / 2) < (q i - c) * τ / 2) (hi : (q i - c) * τ / 2 < Real.pi / 2) :
    angleChart i τ c (toAngleChart i τ c q) = q := by
  funext j
  by_cases h : j = i
  · subst j
    rw [angleChart_self]
    simp only [toAngleChart, ite_true, mul_div_cancel₀ _ ht.ne', Real.arctan_tan lo hi]
    field_simp
  · simp only [angleChart_ne h, toAngleChart, if_neg h]

private theorem toAngle_diff (i : Fin d) {τ : ℝ} (ht : 0 < τ) (c : ℝ) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (toAngleChart i τ c) (angleChart i τ c x) := by
  let y := angleChart i τ c x
  have proj (j : Fin d) : DifferentiableAt ℝ (fun q : Fin d → ℝ => q j) y :=
    (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).differentiableAt
  refine differentiableAt_pi.mpr fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [toAngleChart, ite_true]
    have htan : DifferentiableAt ℝ Real.tan ((y i - c) * τ / 2) := by
      rw [Real.differentiableAt_tan, show y = angleChart i τ c x from rfl, angle_cancel i ht]
      exact (Real.cos_arctan_pos _).ne'
    have hcoord : DifferentiableAt ℝ (fun q : Fin d → ℝ => (q i - c) * τ / 2) y := by
      simp only [div_eq_mul_inv]
      exact (((proj i).sub_const c).mul_const τ).mul_const (2 : ℝ)⁻¹
    simp only [div_eq_mul_inv]
    simpa only [Function.comp_def, div_eq_mul_inv] using (htan.comp y hcoord).mul_const τ⁻¹
  · simp only [toAngleChart, if_neg h]
    exact proj j

private theorem detAt_comp {g f : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    detAt (g ∘ f) x = detAt g (f x) * detAt f x := by
  unfold detAt
  rw [fderiv_comp x hg hf]
  exact LinearMap.det_comp (fderiv ℝ g (f x)).toLinearMap (fderiv ℝ f x).toLinearMap

theorem angleChart_nonsingular (i : Fin d) {τ : ℝ} (ht : 0 < τ) (c : ℝ) (x : Fin d → ℝ) :
    detAt (angleChart i τ c) x ≠ 0 := by
  have h := detAt_comp (toAngle_diff i ht c x) ((angleChart_smooth i τ c).differentiable le_rfl x)
  rw [toAngle_left i ht, show detAt id x = 1 by
    unfold detAt
    rw [fderiv_id]
    exact LinearMap.det_id] at h
  intro he
  rw [he, mul_zero] at h
  exact one_ne_zero h

private theorem chart_fiber (i : Fin d) {τ : ℝ} (ht : 0 < τ) (c : ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (hf : ContDiff ℝ 1 f) (N : ℕ)
    (hb : FiberBound (f ∘ angleChart i τ c) univ N) :
    FiberBound f {q | (q i - c) * τ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} N := by
  intro y ι _ g hg hm hy hr
  have recov (k : ι) : angleChart i τ c (toAngleChart i τ c (g k)) = g k :=
    toAngle_right i ht c (g k) (hm k).1 (hm k).2
  refine hb y ι (fun k => toAngleChart i τ c (g k)) ?_ (fun _ => mem_univ _) ?_ ?_
  · intro k l e
    apply hg
    exact (recov k).symm.trans ((congrArg (angleChart i τ c) e).trans (recov l))
  · intro k
    rw [Function.comp_apply, recov, hy]
  · intro k
    rw [detAt_comp (hf.differentiable le_rfl _) ((angleChart_smooth i τ c).differentiable le_rfl _),
      recov]
    exact mul_ne_zero (hr k) (angleChart_nonsingular i ht c _)

/-- Split at the half-period. This counts the lifts independently including
the two endpoints and does not require any regularity of the value `y`. -/
theorem strip_fiber (i : Fin d) {τ : ℝ} (ht : 0 < τ) (a : ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (hf : ContDiff ℝ 1 f) (N : ℕ)
    (hb : ∀ c, FiberBound (f ∘ angleChart i τ c) univ N) :
    FiberBound f (strip i τ a) (N + N) := by
  classical
  intro y ι _ g hg hm hy hr
  let p : ι → Prop := fun k => g k i * τ ≤ a * τ + Real.pi
  have count (q : ι → Prop) [Fintype {k // q k}] (c : ℝ)
      (h : ∀ k, q k → (g k i - c) * τ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      Fintype.card {k // q k} ≤ N :=
    chart_fiber i ht c f hf N (hb c) y {k // q k} (fun k => g k.1)
      (hg.comp Subtype.val_injective) (fun k => h k.1 k.2) (fun k => hy k.1) (fun k => hr k.1)
  have hl : Fintype.card {k // p k} ≤ N := by
    refine count p ((a * τ + Real.pi / 2) / τ) ?_
    intro k hk
    change g k i * τ ≤ a * τ + Real.pi at hk
    have h₁ := mul_le_mul_of_nonneg_right (hm k).1 ht.le
    rw [sub_mul, div_mul_cancel₀ _ ht.ne']
    constructor <;> linarith [Real.pi_pos]
  have hu : Fintype.card {k // ¬ p k} ≤ N := by
    refine count (fun k => ¬p k) ((a * τ + 3 * Real.pi / 2) / τ) ?_
    intro k hk
    have h₀ : a * τ + Real.pi < g k i * τ := lt_of_not_ge hk
    have h₁ := mul_le_mul_of_nonneg_right (hm k).2 ht.le
    rw [add_mul, planarOrbitPeriod, div_mul_cancel₀ _ ht.ne'] at h₁
    rw [sub_mul, div_mul_cancel₀ _ ht.ne']
    constructor <;> linarith [Real.pi_pos]
  rw [Fintype.card_subtype_compl p] at hu
  omega

#print axioms angleChart_nonsingular
#print axioms strip_fiber
end PaperI.PlanarPacket.Projected

