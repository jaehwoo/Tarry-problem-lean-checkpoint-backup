import PaperILean.ShortProjectionCapsFlow

noncomputable section

namespace PaperI.CommonNullAssignment

open Set MeasureTheory Metric Filter
open scoped ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps

private theorem coframe_speed_affine_bound {T : ℝ} (hT : 0 ≤ T) {d : Plane → ℝ}
    {p q x : Plane} (hd : |d x| ≤ T) :
    |(q - p).1 - d x * (q - p).2| + |(q - p).2| ≤ (T + 2) * dist q p := by
  have hdist : dist q p = max |(q-p).1| |(q-p).2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rfl
  have h₁ : |(q-p).1| ≤ dist q p := hdist.symm ▸ le_max_left ..
  have h₂ : |(q-p).2| ≤ dist q p := hdist.symm ▸ le_max_right ..
  calc
    _ ≤ |(q-p).1| + |d x| * |(q-p).2| + |(q-p).2| := by
      rw [← abs_mul]
      exact add_le_add_right (abs_sub _ _) _
    _ ≤ dist q p + T * dist q p + dist q p := by
      exact add_le_add (add_le_add h₁ (mul_le_mul hd h₂ (abs_nonneg _) hT)) h₂
    _ = _ := by ring

/-- A short affine segment can leave neither the actual certified carrier nor
the ambient branch. A bound for the slope on the carrier suffices. -/
private theorem certified_box_short_affine_reach {P δ M T : ℝ} {C Cf : ℕ} {E : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ} {p q : Plane}
    (hT : 0 ≤ T) (hM : 1 ≤ M) (B : CertifiedBox P δ M C Cf E d v frame p)
    (hd : ∀ x ∈ E, |d x| ≤ T) (hnear : dist q p < 1/(T+2)) :
    IntrinsicReach B.carrier d p q 1 := by
  let γ : ℝ → Plane := fun t => p + t • (q-p)
  let speed := (T+2) * dist q p
  have hT' : 0 < T + 2 := by linarith
  have hspeed : speed < 1 := by
    dsimp only [speed]
    simpa only [mul_comm (T+2)] using (lt_div_iff₀ hT').mp hnear
  have hsp₀ : 0 ≤ speed := mul_nonneg hT'.le dist_nonneg
  have hDer (t : ℝ) : HasDerivAt γ (q-p) t := by
    simpa only [γ, one_smul] using ((hasDerivAt_id t).smul_const (q-p)).const_add p
  have hCont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by simp [γ]
  have hAC (t : ℝ) : ACPath γ t := by
    have hLip : LipschitzPath γ t := by
      refine ⟨⟨‖q-p‖, norm_nonneg _⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
      intro a _ b _
      rw [show dist (γ a) (γ b) = ‖(a-b) • (q-p)‖ by
        rw [dist_eq_norm]
        congr 1
        simp only [γ, add_sub_add_left_eq_sub, sub_smul]]
      rw [norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm]
      rfl
    exact lipschitz_acPath hLip
  have hlength (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
      (hStay : ∀ r ∈ Ico 0 t, γ r ∈ B.carrier) : acLength d γ t < ENNReal.ofReal 1 := by
    have hbound : acLength d γ t ≤ ENNReal.ofReal speed := by
      unfold acLength
      calc
        _ ≤ ∫⁻ r in Ioc (0:ℝ) t, ENNReal.ofReal speed := by
          apply lintegral_mono_ae
          rw [← restrict_Ioo_eq_restrict_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          unfold coframeSpeed
          rw [(hDer r).deriv]
          exact ENNReal.ofReal_le_ofReal (coframe_speed_affine_bound hT
            (hd _ (B.carrier_subset (hStay r ⟨hr.1.le,hr.2⟩))))
        _ = ENNReal.ofReal speed * ENNReal.ofReal t := by
          simp [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
        _ ≤ ENNReal.ofReal speed := by
          exact mul_le_of_le_one_right' ((ENNReal.ofReal_le_ofReal ht₁).trans_eq ENNReal.ofReal_one)
    exact hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hsp₀).mpr hspeed)
  have hMaps : MapsTo γ (Icc 0 1) B.carrier := by
    intro t ht
    by_contra hout
    let exits := Icc (0:ℝ) 1 ∩ γ ⁻¹' B.carrierᶜ
    have hclosed : IsClosed exits := isClosed_Icc.inter (B.isOpen_carrier.isClosed_compl.preimage hCont)
    obtain ⟨u, hu⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
      (show exits.Nonempty from ⟨t, ht, hout⟩)
    have hStay (r : ℝ) (hr : r ∈ Ico 0 u) : γ r ∈ B.carrier := by
      by_contra hOut
      have hrExit : r ∈ exits := ⟨⟨hr.1, hr.2.le.trans hu.1.1.2⟩, hOut⟩
      exact (not_le_of_gt hr.2) (hu.2 hrExit)
    have hExit : ACFirstExit B.carrier p u γ := ⟨hu.1.1.1, hγ0, hAC u, hStay, hu.1.2⟩
    exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hM).trans (B.buffer u γ hExit)))
      (hlength u hu.1.1.1 hu.1.1.2 hStay)
  refine ⟨1, zero_le_one, γ, hAC 1, hγ0, hγ1, hMaps, ?_⟩
  exact hlength 1 zero_le_one le_rfl (fun r hr => hMaps ⟨hr.1, hr.2.le⟩)

/-- Preserve the actual branch and local frame certificate at a closure
point, with at most one unit of coframe buffer used. -/
theorem certified_box_on_closure {P δ M T : ℝ} {C Cf : ℕ} {E A : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ}
    (hT : 0 ≤ T) (hM : 1 ≤ M) (hd : ∀ q ∈ E, |d q| ≤ T)
    (box : ∀ p ∈ A, CertifiedBox P δ M C Cf E d v frame p) {q : Plane}
    (hq : q ∈ closure A) : Nonempty (CertifiedBox P δ (M-1) C Cf E d v frame q) := by
  have hR : 0 < 1/(T+2) := by positivity
  obtain ⟨p, hp, hnear⟩ := Metric.mem_closure_iff.mp hq (1/(T+2)) hR
  let B := box p hp
  have hReach := certified_box_short_affine_reach hT hM B hd hnear
  have hAny : IntrinsicReach univ d p q 1 := by
    obtain ⟨r, hr, γ, hac, h0, h1, _, hlen⟩ := hReach
    exact ⟨r, hr, γ, hac, h0, h1, fun _ _ => mem_univ _, hlen⟩
  obtain ⟨hIn, hBuffer⟩ := buffer_after_reach B.isOpen_carrier B.mem_carrier B.buffer zero_le_one hM hAny
  exact ⟨⟨B.carrier, B.isOpen_carrier, B.carrier_subset, hIn, hBuffer, B.small_rates, B.frame_comparison⟩⟩

end PaperI.CommonNullAssignment
