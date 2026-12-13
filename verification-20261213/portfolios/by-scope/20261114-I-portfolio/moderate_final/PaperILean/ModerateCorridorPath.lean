import PaperILean.ModerateCorridorRanges
import PaperILean.CorridorIntrinsicPaths

/-! Horizontal–centerline–horizontal paths inside the original cell. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands

private theorem acLength_equals_ofReal {γ : ℝ → Plane} {d : Plane → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hI : IntervalIntegrable (coframeSpeed d γ) volume 0 T) :
    acLength d γ T = ENNReal.ofReal (coframeLength d γ T) := by
  have hi : Integrable (coframeSpeed d γ) (volume.restrict (Ioc 0 T)) := by
    simpa only [uIoc_of_le hT] using (intervalIntegrable_iff.mp hI)
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun t => show 0 ≤ coframeSpeed d γ t by unfold coframeSpeed; positivity))
  simpa only [acLength,coframeLength,intervalIntegral.integral_of_le hT] using he.symm

private theorem horizontal_reach {a b y₀ y₁ z R : ℝ} {l r : ℝ → ℝ} {d : Plane → ℝ}
    (hz : z ∈ Ioo a b) (h₀ : y₀ ∈ Ioo (l z) (r z)) (h₁ : y₁ ∈ Ioo (l z) (r z))
    (hR : |y₁-y₀| < R) : IntrinsicReach (graphCorridor a b l r) d (y₀,z) (y₁,z) R := by
  have forward (u v : ℝ) (hu : u ∈ Ioo (l z) (r z)) (hv : v ∈ Ioo (l z) (r z))
      (h : u ≤ v) (hlen : v-u < R) : IntrinsicReach (graphCorridor a b l r) d (u,z) (v,z) R := by
    let γ := corridorEnd z u
    have hT : 0 ≤ v-u := sub_nonneg.mpr h
    have hg : MapsTo γ (Icc 0 (v-u)) (graphCorridor a b l r) := by
      intro t ht
      refine ⟨hz,?_,?_⟩
      · change l z < u+t
        linarith [hu.1,ht.1]
      · change u+t < r z
        linarith [hv.2,ht.2]
    have hlen' : acLength d γ (v-u) = ENNReal.ofReal (v-u) := by
      have he : coframeSpeed d γ = fun _ => 1 := funext (corridorEnd_coframeSpeed d z u)
      rw [acLength_equals_ofReal hT (by rw [he]; exact continuous_const.intervalIntegrable _ _),
        coframeLength,he,intervalIntegral.integral_const]
      simp
    refine ⟨v-u,hT,γ,corridorEnd_acPath z u _,by simp [γ,corridorEnd],?_,hg,?_⟩
    · simp [γ,corridorEnd]
    · exact hlen' ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlen
  rcases le_total y₀ y₁ with h | h
  · exact forward _ _ h₀ h₁ h (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hR)
  · apply IntrinsicReach.symm
    exact forward _ _ h₁ h₀ h (by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hR)

private theorem central_reach {a b z₀ z₁ w h T R : ℝ} {l r : ℝ → ℝ} {d : Plane → ℝ}
    (hw : 0 < w) (hh : 0 ≤ h)
    (hwidth : ∀ z ∈ Ioo a b, w ≤ corridorWidth l r z)
    (hΓ : ∀ z ∈ Ioo a b, DifferentiableAt ℝ (corridorMid l r) z)
    (hd : ∀ p ∈ graphCorridor a b l r, |d p| ≤ T)
    (hα : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h)
    (hz₀ : z₀ ∈ Ioo a b) (hz₁ : z₁ ∈ Ioo a b)
    (hR : (1+2*h)*|z₁-z₀| < R) :
    IntrinsicReach (graphCorridor a b l r) d (corridorMid l r z₀,z₀) (corridorMid l r z₁,z₁) R := by
  let Γ := corridorMid l r
  have hout (z : ℝ) (hz : z ∈ Ioo a b) : (Γ z,z) ∈ graphCorridor a b l r := by
    have h := hwidth z hz
    refine ⟨hz,?_,?_⟩
    · change l z < Γ z
      dsimp [Γ,corridorMid,corridorWidth] at h ⊢
      linarith
    · change Γ z < r z
      dsimp [Γ,corridorMid,corridorWidth] at h ⊢
      linarith
  have forward (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t)
      (hLen : (1+2*h)*(t-s) < R) :
      IntrinsicReach (graphCorridor a b l r) d (Γ s,s) (Γ t,t) R := by
    let γ := corridorSide s Γ
    have hΔ : 0 ≤ t-s := sub_nonneg.mpr hst
    have hI (u : ℝ) (hu : u ∈ Icc 0 (t-s)) : s+u ∈ Ioo a b :=
      ⟨by linarith [hs.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hmap : MapsTo γ (Icc 0 (t-s)) (graphCorridor a b l r) :=
      fun u hu => hout (s+u) (hI u hu)
    have hT0 : 0 ≤ T := (abs_nonneg _).trans (hd _ (hout s hs))
    have hΓB (u : ℝ) (hu : u ∈ Ioo a b) : |deriv Γ u| ≤ 2*h+T := by
      have h := (abs_sub_le (deriv Γ u) (d (Γ u,u)) 0).trans
        (add_le_add (hα u hu) (by simpa using hd _ (hout u hu)))
      simpa only [sub_zero] using h
    have hLip : LipschitzPath γ (t-s) := by
      let M : ℝ≥0 := ⟨2*h+T+1,by positivity⟩
      refine ⟨M,?_⟩
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      simp only [γ,corridorSide,Prod.dist_eq,Real.dist_eq]
      have hdiff := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le hΓ
        (fun z hz => by simpa only [Real.norm_eq_abs] using hΓB z hz) (hI v hv) (hI u hu)
      have ha : s+u-(s+v) = u-v := by ring
      rw [Real.norm_eq_abs,Real.norm_eq_abs,ha] at hdiff
      rw [ha]
      have hM : (M : ℝ) = 2*h+T+1 := rfl
      rw [hM]
      exact max_le (hdiff.trans (by nlinarith only [abs_nonneg (u-v)]))
        (by nlinarith only [mul_nonneg (show 0 ≤ (2*h+T : ℝ) from by positivity) (abs_nonneg (u-v))])
    have hspeed (u : ℝ) (hu : u ∈ Ioo 0 (t-s)) : coframeSpeed d γ u ≤ 1+2*h := by
      have he := corridorSide_deriv (a := s) (b := t) (f := Γ)
        (fun z hz => (hΓ z (Ioo_subset_Ioo hs.1.le ht.2.le hz)).hasDerivAt) hu
      rw [coframeSpeed,he.deriv]
      have hα' := hα (s+u) (hI u (Ioo_subset_Icc_self hu))
      unfold corridorResidual at hα'
      change |deriv Γ (s+u) - d (Γ (s+u),s+u)*1| + |(1:ℝ)| ≤ _
      simpa only [mul_one,abs_one,add_comm] using add_le_add_right hα' 1
    have hAC : ACPath γ (t-s) := lipschitz_acPath hLip
    refine ⟨t-s,hΔ,γ,hAC,by simp [γ,corridorSide],?_,hmap,?_⟩
    · simp [γ,corridorSide,show s+(t-s)=t by ring]
    · have hAE : ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) (t-s)),
          ENNReal.ofReal (coframeSpeed d γ u) ≤ ENNReal.ofReal (1+2*h) := by
        rw [← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall (fun u hu => ENNReal.ofReal_le_ofReal (hspeed u hu))
      unfold acLength
      apply (lintegral_mono_ae hAE).trans_lt
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,
        ← ENNReal.ofReal_mul (show 0 ≤ 1+2*h by positivity)]
      simp only [sub_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith only [hLen,hΔ,mul_nonneg (show 0 ≤ 1+2*h by positivity) hΔ])).2 hLen
  rcases le_total z₀ z₁ with h | h
  · exact forward _ _ hz₀ hz₁ h (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hR)
  · apply IntrinsicReach.symm
    exact forward _ _ hz₁ hz₀ h (by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hR)

/-- All unchanged original labels reach every point of the retained ribbon inside the cell. -/
theorem original_anchor_reaches_ribbon {a b w h T R : ℝ} {l r : ℝ → ℝ} {d : Plane → ℝ}
    (hw : 1 ≤ w) (hH : 1 ≤ b-a) (hh : 0 ≤ h) (hR : R ≤ w)
    (hwidth : ∀ z ∈ Ioo a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w)
    (hΓ : ∀ z ∈ Ioo a b, DifferentiableAt ℝ (corridorMid l r) z)
    (hd : ∀ p ∈ graphCorridor a b l r, |d p| ≤ T)
    (hα : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h)
    {p q : Plane} (hp : p ∈ graphCorridor a b l r) (hq : q ∈ ribbon (corridorMid l r) a b R) :
    IntrinsicReach (graphCorridor a b l r) d p q (12*geomLength w (b-a) h) := by
  let Γ := corridorMid l r
  let H := b-a
  have hqp := ribbon_contained (fun z hz => hR.trans (hwidth z hz).1) hq
  have hm (z : ℝ) (hz : z ∈ Ioo a b) : Γ z ∈ Ioo (l z) (r z) := by
    have h := (hwidth z hz).1
    dsimp [Γ,corridorMid,corridorWidth] at h ⊢
    exact ⟨by linarith,by linarith⟩
  have hP : |Γ p.2-p.1| < 3*w := by
    have h := (hwidth p.2 hp.1).2
    dsimp [Γ,corridorMid,corridorWidth] at h ⊢
    apply abs_lt.mpr
    exact ⟨by linarith [hp.2.2],by linarith [hp.2.1]⟩
  have hQ : |q.1-Γ q.2| < 3*w := by
    have h := (hwidth q.2 hqp.1).2
    dsimp [Γ,corridorMid,corridorWidth] at h ⊢
    apply abs_lt.mpr
    exact ⟨by linarith [hqp.2.1],by linarith [hqp.2.2]⟩
  have hpq : |q.2-p.2| ≤ H := abs_le.mpr ⟨by dsimp [H]; linarith [hqp.1.1,hp.1.2],
    by dsimp [H]; linarith [hqp.1.2,hp.1.1]⟩
  have hmarg : (1+2*h)*|q.2-p.2| < (2+2*h)*H :=
    (mul_le_mul_of_nonneg_left hpq (by positivity)).trans_lt
      (by nlinarith only [show 1 ≤ H from hH])
  have hpM := horizontal_reach hp.1 hp.2 (hm p.2 hp.1) (d := d) hP
  have hMQ := horizontal_reach hqp.1 (hm q.2 hqp.1) hqp.2 (d := d) hQ
  have hc := central_reach (by linarith : 0 < w) hh (fun z hz => (hwidth z hz).1)
    hΓ hd hα hp.1 hqp.1 hmarg
  have hreach := IntrinsicReach.trans (by positivity : 0 ≤ 3*w +(2+2*h)*H) (by positivity)
    (IntrinsicReach.trans (by positivity) (by positivity) hpM hc) hMQ
  have hwL : w ≤ geomLength w H h := le_max_left _ _
  have hHL : H ≤ geomLength w H h := (le_max_left _ _).trans (le_max_right _ _)
  have hhL : h*H ≤ geomLength w H h := (le_max_right _ _).trans (le_max_right _ _)
  apply hreach.mono
  change 3*w+(2+2*h)*H+3*w ≤ _
  nlinarith only [hwL,hHL,hhL,show 1 ≤ H from hH]

end PaperI.ModerateCorridor
