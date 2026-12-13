import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! A local quantitative real implicit estimate anchored at an exact root.
This supplies the analytic continuation mechanism in I1305 on a small ball,
without requiring a second root to serve as its anchor. -/
noncomputable section
namespace PaperI
open Metric Set
open scoped NNReal

variable {U E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private def gaussRealNewton (Q : U × E → V) (A : E ≃L[ℝ] V) (a : U) (w : E) : E :=
  w - A.symm (Q (a,w))

private theorem gaussRealNewton_root {Q : U × E → V} {A : E ≃L[ℝ] V} {a : U} {w : E} :
    gaussRealNewton Q A a w = w ↔ Q (a,w) = 0 := by
  simp [gaussRealNewton, sub_eq_self]

private theorem gaussRealNewton_half_contraction (Q : U × E → V) (A : E ≃L[ℝ] V)
    (a : U) (ρ : ℝ)
    (hdiff : ∀ w ∈ closedBall (0 : E) ρ, DifferentiableAt ℝ (fun v => Q (a,v)) w)
    (hD : ∀ w ∈ closedBall (0 : E) ρ,
      ‖A.symm.toContinuousLinearMap.comp
        (A.toContinuousLinearMap - fderiv ℝ (fun v => Q (a,v)) w)‖ ≤ (1 / 2 : ℝ)) :
    ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      ‖gaussRealNewton Q A a x - gaussRealNewton Q A a y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hchange (w : E) :
      A.symm.toContinuousLinearMap.comp
        (A.toContinuousLinearMap - fderiv ℝ (fun v => Q (a,v)) w) =
      ContinuousLinearMap.id ℝ E -
        A.symm.toContinuousLinearMap.comp (fderiv ℝ (fun v => Q (a,v)) w) := by
    ext x
    simp
  have hd (w) (hw : w ∈ closedBall (0 : E) ρ) :
      HasFDerivAt (gaussRealNewton Q A a)
        (A.symm.toContinuousLinearMap.comp
          (A.toContinuousLinearMap - fderiv ℝ (fun v => Q (a,v)) w)) w := by
    rw [hchange]
    exact (hasFDerivAt_id w).sub (A.symm.hasFDerivAt.comp w (hdiff w hw).hasFDerivAt)
  intro x hx y hy
  exact (convex_closedBall (0 : E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hd w hw).hasFDerivWithinAt) hD hy hx

private theorem gaussRealNewton_exists [CompleteSpace E] (Q : U × E → V) (A : E ≃L[ℝ] V)
    (a : U) (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 2 * ε ≤ ρ)
    (hq : ‖A.symm (Q (a,0))‖ ≤ ε)
    (hcon : ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      ‖gaussRealNewton Q A a x - gaussRealNewton Q A a y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ∃ x ∈ closedBall (0 : E) ρ, Q (a,x) = 0 ∧ ‖x‖ ≤ 2 * ε ∧
      ∀ y ∈ closedBall (0 : E) ρ, Q (a,y) = 0 → y = x := by
  let T := gaussRealNewton Q A a
  have hzero : (0 : E) ∈ closedBall (0 : E) ρ := mem_closedBall_self hρ.le
  have hTzero : ‖T 0‖ ≤ ε := by simpa [T, gaussRealNewton] using hq
  have hmap : MapsTo T (closedBall (0 : E) ρ) (closedBall (0 : E) ρ) := by
    intro x hx
    have hcx : ‖T x - T 0‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
      simpa using hcon x hx 0 hzero
    have ht : ‖T x‖ ≤ ‖T x - T 0‖ + ‖T 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (T x - T 0) (T 0)
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    linarith
  have hT : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict T _ _) := by
    refine ⟨by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm] using
      hcon x.val x.property y.val y.property
  obtain ⟨x,hx,hfix,_,_⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmap hT hzero (edist_ne_top _ _)
  change T x = x at hfix
  have hqx := gaussRealNewton_root.mp hfix
  have hxnorm : ‖x‖ ≤ 2 * ε := by
    have hcx : ‖T x - T 0‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
      simpa using hcon x hx 0 hzero
    have ht : ‖T x‖ ≤ ‖T x - T 0‖ + ‖T 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (T x - T 0) (T 0)
    rw [hfix] at hcx ht
    linarith
  refine ⟨x,hx,hqx,hxnorm,?_⟩
  intro y hy hqy
  have h := hcon y hy x hx
  change ‖T y - T x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ at h
  have hfy : T y = y := gaussRealNewton_root.mpr hqy
  rw [hfy,hfix] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

theorem originalGauss_anchored_real_root [NormedAddCommGroup U] [CompleteSpace E]
    (Q : U × E → V) (A : E ≃L[ℝ] V)
    (B D : ℝ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hA : ‖A.symm.toContinuousLinearMap‖ ≤ B)
    (hzero : Q (0,0) = 0)
    (hdiff : ∀ a : U, ∀ w : E, ‖a‖ ≤ 1 → ‖w‖ ≤ 1 →
      DifferentiableAt ℝ (fun v => Q (a,v)) w)
    (hvar : ∀ a : U, ∀ w : E, ‖a‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖A.toContinuousLinearMap - fderiv ℝ (fun v => Q (a,v)) w‖ ≤ D * (‖a‖ + ‖w‖))
    (hparam : ∀ a b : U, ∀ w : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖Q (a,w) - Q (b,w)‖ ≤ D * ‖a - b‖) :
    let ρ := 1 / (4 * B * D)
    let η := ρ / (4 * B * D)
    ∃ b : U → E, b 0 = 0 ∧ ContinuousOn b (ball 0 η) ∧
      (∀ a ∈ ball (0 : U) η, Q (a,b a) = 0 ∧ ‖b a‖ ≤ 2 * B * D * ‖a‖ ∧ ‖b a‖ ≤ ρ / 2) ∧
      ∀ a ∈ ball (0 : U) η, ∀ w ∈ closedBall (0 : E) ρ, Q (a,w) = 0 → w = b a := by
  let ρ : ℝ := 1 / (4 * B * D)
  let η : ℝ := ρ / (4 * B * D)
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  have hBD : 1 ≤ B * D := one_le_mul_of_one_le_of_one_le hB hD
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hρId : 4 * B * D * ρ = 1 := by
    dsimp [ρ]
    field_simp
  have hηId : 4 * B * D * η = ρ := by
    dsimp only [η]
    field_simp
  have hρone : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * B * D)).2
    nlinarith
  have hηρ : η ≤ ρ := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * B * D)).2
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hBD)]
  have hball (a) (ha : a ∈ ball (0 : U) η) : ‖a‖ ≤ η := by
    simpa only [mem_ball, dist_zero_right] using (mem_ball.mp ha).le
  have hclosed (w) (hw : w ∈ closedBall (0 : E) ρ) : ‖w‖ ≤ ρ := by
    simpa only [mem_closedBall, dist_zero_right] using mem_closedBall.mp hw
  have hcon (a) (ha : a ∈ ball (0 : U) η) :=
    gaussRealNewton_half_contraction Q A a ρ
      (fun w hw => hdiff a w ((hball a ha).trans (hηρ.trans hρone)) ((hclosed w hw).trans hρone))
      (fun w hw => calc
        _ ≤ ‖A.symm.toContinuousLinearMap‖ *
            ‖A.toContinuousLinearMap - fderiv ℝ (fun v => Q (a,v)) w‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * (D * (‖a‖ + ‖w‖)) := mul_le_mul hA (hvar a w
          ((hball a ha).trans (hηρ.trans hρone)) ((hclosed w hw).trans hρone))
          (norm_nonneg _) hB0.le
        _ ≤ 1 / 2 := by
          have hsum : ‖a‖ + ‖w‖ ≤ 2 * ρ := by linarith [(hball a ha).trans hηρ, hclosed w hw]
          calc
            _ ≤ B * (D * (2 * ρ)) := by gcongr
            _ = 1 / 2 := by linarith only [hρId])
  have hex (a) (ha : a ∈ ball (0 : U) η) :
      ∃ b ∈ closedBall (0 : E) ρ, Q (a,b) = 0 ∧ ‖b‖ ≤ 2 * (B * D * ‖a‖) ∧
        ∀ w ∈ closedBall (0 : E) ρ, Q (a,w) = 0 → w = b := by
    apply gaussRealNewton_exists Q A a ρ (B * D * ‖a‖) hρ
    · have h := mul_le_mul_of_nonneg_left (hball a ha) (show 0 ≤ B * D by positivity)
      linarith only [h,hηId,hρ.le]
    · have hparam0 := hparam a 0 0 ((hball a ha).trans (hηρ.trans hρone)) (by simp) (by simp)
      rw [hzero,sub_zero,sub_zero] at hparam0
      calc
        _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Q (a,0)‖ :=
          A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ B * (D * ‖a‖) := mul_le_mul hA hparam0 (norm_nonneg _) hB0.le
        _ = _ := by ring
    · exact hcon a ha
  classical
  let b : U → E := fun a => if ha : a ∈ ball (0 : U) η then (hex a ha).choose else 0
  have hb (a) (ha : a ∈ ball (0 : U) η) :
      b a ∈ closedBall (0 : E) ρ ∧ Q (a,b a)=0 ∧ ‖b a‖ ≤ 2 * (B * D * ‖a‖) ∧
        ∀ w ∈ closedBall (0 : E) ρ, Q (a,w)=0 → w=b a := by
    simpa only [b,dif_pos ha] using (hex a ha).choose_spec
  have hb0 : b 0 = 0 := by
    have hz := (hb 0 (mem_ball_self hη)).2.2.2 0 (mem_closedBall_self hρ.le) hzero
    exact hz.symm
  have hLip : LipschitzOnWith ⟨2 * B * D, by positivity⟩ b (ball 0 η) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha a' ha'
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hcon a ha (b a) (hb a ha).1 (b a') (hb a' ha').1
    have hFixa : gaussRealNewton Q A a (b a) = b a := gaussRealNewton_root.mpr (hb a ha).2.1
    have hFixb : gaussRealNewton Q A a' (b a') = b a' := gaussRealNewton_root.mpr (hb a' ha').2.1
    rw [hFixa] at h1
    have h2 : ‖gaussRealNewton Q A a (b a') - b a'‖ ≤ B * (D * ‖a - a'‖) := by
      have he : gaussRealNewton Q A a (b a') - b a' =
          -(A.symm (Q (a,b a') - Q (a',b a'))) := by
        conv_lhs => rhs; rw [← hFixb]
        simp [gaussRealNewton]
      simp only [he,norm_neg]
      exact (A.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hA
          (hparam a a' (b a') ((hball a ha).trans (hηρ.trans hρone))
            ((hball a' ha').trans (hηρ.trans hρone))
            ((hclosed _ (hb a' ha').1).trans hρone)) (norm_nonneg _) hB0.le)
    have ht := dist_triangle (b a) (gaussRealNewton Q A a (b a')) (b a')
    simp only [dist_eq_norm] at ht
    change ‖b a-b a'‖ ≤ (2 * B * D) * ‖a-a'‖
    linarith only [ht,h1,h2]
  refine ⟨b,hb0,hLip.continuousOn,?_,fun a ha => (hb a ha).2.2.2⟩
  intro a ha
  have h := (hb a ha).2
  have hsmall := mul_le_mul_of_nonneg_left (hball a ha) (show 0 ≤ B * D by positivity)
  exact ⟨h.1, by linarith only [h.2.1], by linarith only [h.2.1,hsmall,hηId]⟩

end PaperI
