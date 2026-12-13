import PaperILean.OriginalFullParentAC
import PaperILean.OriginalFullParentCoreRates

/-! The coframe comparison yields the required first-exit length for every
absolutely continuous path. The exit is taken inside the actual model box. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
open PaperI.BoundedCharacteristic

theorem norm_le_coframe_speed (η : ℝ) (hη : |η| ≤ 1) (v : Plane) :
    ‖v‖ ≤ |v.1-η*v.2|+|v.2| := by
  have h := (abs_add (v.1-η*v.2) (η*v.2))
  rw [sub_add_cancel,abs_mul] at h
  have hb := mul_le_of_le_one_left (abs_nonneg v.2) hη
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by linarith only [h,hb]) (le_add_of_nonneg_left (abs_nonneg _))

theorem acPath_continuousOn_original {p : ℝ → Plane} {T : ℝ}
    (hT : 0 ≤ T) (hp : ACPath p T) : ContinuousOn p (Icc 0 T) := by
  obtain ⟨g,hg,_,hh⟩ := hp
  let G := fun t : ℝ => ∫ r in (0:ℝ)..t, g r
  have hG : ContinuousOn G (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le hT]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hg
  have hFdiff {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) :
      G b-G a = ∫ r in a..b, g r := by
    have h₁ : IntervalIntegrable g volume 0 a := hg.mono_set (by
      rw [uIcc_of_le ha.1,uIcc_of_le hT]
      exact Icc_subset_Icc_right ha.2)
    have h₂ : IntervalIntegrable g volume a b := hg.mono_set (by
      rw [uIcc_of_le hT]
      exact uIcc_subset_Icc ha hb)
    have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    change G a + (∫ r in a..b, g r) = G b at he
    linarith
  have hdist {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) :
      dist (p a) (p b) ≤ dist (G a) (G b) := by
    rw [Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm]
      exact (hh a ha b hb hab).trans (by rw [← hFdiff ha hb]; exact le_abs_self _)
    · rw [dist_comm (p a)]
      exact (hh b hb a ha hba).trans (by rw [← hFdiff hb ha]; exact le_abs_self _)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨r,hr,hnear⟩ := Metric.continuousOn_iff.mp hG x hx ε hε
  exact ⟨r,hr,fun y hy hyx => (hdist hy hx).trans_lt (hnear y hy hyx)⟩

theorem acPath_restrict_original {p : ℝ → Plane} {T b : ℝ} (hb : 0 ≤ b) (hbT : b ≤ T)
    (h : ACPath p T) : ACPath p b := by
  obtain ⟨g,hg,hg₀,hh⟩ := h
  have hsub : Icc (0:ℝ) b ⊆ Icc 0 T := Icc_subset_Icc_right hbT
  refine ⟨g,hg.mono_set ?_,hg₀,fun x hx y hy hxy => hh x (hsub hx) y (hsub hy) hxy⟩
  rwa [uIcc_of_le hb,uIcc_of_le (hb.trans hbT)]

theorem model_reparam_acPath (γ : ℝ) (p : ℝ → Plane) {T K : ℝ} (hK : 0 ≤ K)
    (hp : ACPath p T) (hz : ∀ t ∈ Icc 0 T, |(p t).2| ≤ K) :
    ACPath (fun t => originalNullCartesianParameters γ (p t)) T := by
  obtain ⟨g,hg,hgn,hg'⟩ := hp
  let L := 1 + |γ| * K
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [mul_nonneg (abs_nonneg γ) hK]
  refine ⟨fun t => L*g t,hg.const_mul _,fun t => mul_nonneg (by linarith) (hgn t),?_⟩
  intro s hs t ht hst
  rw [intervalIntegral.integral_const_mul]
  have he (q r : Plane) (hq : |q.2| ≤ K) (hr : |r.2| ≤ K) :
      dist (originalNullCartesianParameters γ q) (originalNullCartesianParameters γ r) ≤ L*dist q r := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    have h₁ : |q.1-r.1| ≤ dist q r := by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_left _ _
    have h₂ : |q.2-r.2| ≤ dist q r := by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right _ _
    have hsum : |q.2+r.2| ≤ 2*K := (abs_add _ _).trans (by linarith)
    have hmul : |γ*(q.2^2-r.2^2)/2| ≤ |γ| * K * dist q r := by
      rw [show q.2^2-r.2^2 = (q.2-r.2)*(q.2+r.2) by ring,abs_div,abs_mul,abs_mul,
        abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      have hh := mul_le_mul (le_refl |γ|) (mul_le_mul h₂ hsum (abs_nonneg _) (dist_nonneg))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      linarith only [hh]
    apply max_le
    · change |(q.1-γ*q.2^2/2)-(r.1-γ*r.2^2/2)| ≤ L*dist q r
      rw [show (q.1-γ*q.2^2/2)-(r.1-γ*r.2^2/2) = (q.1-r.1)-γ*(q.2^2-r.2^2)/2 by ring]
      have hj := (abs_sub _ _).trans (add_le_add h₁ hmul)
      dsimp [L]
      nlinarith only [hj]
    · change |q.2-r.2| ≤ L*dist q r
      exact h₂.trans (le_mul_of_one_le_left dist_nonneg hL)
  exact (he _ _ (hz s hs) (hz t ht)).trans (mul_le_mul_of_nonneg_left (hg' s hs t ht hst) (by linarith))

def modelCarrier (γ R : ℝ) : Set Plane := originalNullCartesianParameters γ ⁻¹' ball 0 R

theorem modelCarrier_isOpen (γ R : ℝ) : IsOpen (modelCarrier γ R) :=
  isOpen_ball.preimage (continuous_iff_continuousAt.mpr fun p =>
    (originalNullCartesian_hasFDerivAt γ p).continuousAt)

theorem original_model_box_has_buffer (γ R M : ℝ) (hM : 0 ≤ M)
    (η : Plane → ℝ) (he : ∀ q ∈ ball (0 : Plane) R, |η q| ≤ 1)
    (d : Plane → ℝ) (hd : EqOn d (actualSlope γ η) (modelCarrier γ R))
    (q : Plane) (hq : ‖originalNullCartesianParameters γ q‖+M ≤ R) :
    HasACBuffer (modelCarrier γ R) d q M := by
  intro T p hExit
  obtain ⟨hT,hp0,hAC,hstay,hout⟩ := hExit
  let w := fun t => originalNullCartesianParameters γ (p t)
  have hR : 0 ≤ R := by linarith [norm_nonneg (originalNullCartesianParameters γ q)]
  have hcont := acPath_continuousOn_original hT hAC
  have hzcont : ContinuousOn (fun t => |(p t).2|) (Icc 0 T) := hcont.snd.abs
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hzcont
  let K' := max 0 K
  have hzClose (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : |(p t).2| ≤ K' := by
    simpa only [Real.norm_eq_abs,abs_abs] using (hK t ht).trans (le_max_right (0:ℝ) K)
  have hwAC : ACPath w T := model_reparam_acPath γ p (le_max_left _ _) hAC hzClose
  have hmove := ACPath_displacement_le_speed hT hwAC
  have hdiff := ACPath_ae_differentiable hT hAC
  have hdiff' : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), DifferentiableAt ℝ p t := by
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  have hchange : (∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal ‖deriv w t‖) ≤ acLength d p T := by
    apply lintegral_mono_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hdiff,ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hst := hstay t ⟨hmem.1.le,hmem.2⟩
    have hη := he (w t) hst
    have hwork := norm_le_coframe_speed (η (w t)) hη (deriv w t)
    have hD : deriv w t = originalNullCartesianDerivative γ (p t) (deriv p t) :=
      ((originalNullCartesian_hasFDerivAt γ (p t)).comp_hasDerivAt t ht.hasDerivAt).deriv
    unfold coframeSpeed
    apply ENNReal.ofReal_le_ofReal
    apply hwork.trans_eq
    rw [hD,hd hst]
    simp [originalNullCartesianDerivative,actualSlope,w]
    ring_nf
  have hstart : ‖w 0‖+M ≤ R := by simpa [w,hp0] using hq
  have hend : R ≤ ‖w T‖ := by simpa [w,modelCarrier,mem_ball] using hout
  have hnorm := norm_sub_norm_le (w T) (w 0)
  exact (ENNReal.ofReal_le_ofReal (by linarith only [hstart,hend,hnorm] : M ≤ ‖w T-w 0‖)).trans
    (hmove.trans hchange)

def outerExitTime (E : Set Plane) (v : ℝ → Plane) (T : ℝ) : ℝ :=
  sInf (Icc (0:ℝ) T ∩ v ⁻¹' Eᶜ)

theorem model_box_buffer_to_outer_exit {D E : Set Plane} {d : Plane → ℝ} {p : Plane} {M T : ℝ}
    (hD : IsOpen D) (hsub : D ⊆ E) (hb : HasACBuffer D d p M)
    (v : ℝ → Plane) (hT : 0 ≤ T) (hzero : v 0 = p) (hAC : ACPath v T) (hex : v T ∉ E) :
    ENNReal.ofReal M ≤ acLength d v (outerExitTime E v T) := by
  let exits := Icc (0:ℝ) T ∩ v ⁻¹' Dᶜ
  have hclosed : IsClosed exits := (acPath_continuousOn_original hT hAC).preimage_isClosed_of_isClosed
    isClosed_Icc hD.isClosed_compl
  have hnonempty : exits.Nonempty := ⟨T,⟨⟨hT,le_rfl⟩,fun h => hex (hsub h)⟩⟩
  obtain ⟨t, ht⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast hnonempty
  have hfirst (s : ℝ) (hs : s ∈ Ico (0:ℝ) t) : v s ∈ D := by
    by_contra hnot
    exact (not_le_of_gt hs.2) (ht.2
      (show s ∈ exits from ⟨⟨hs.1,hs.2.le.trans ht.1.1.2⟩,hnot⟩))
  have hshort := hb t v ⟨ht.1.1.1,hzero,acPath_restrict_original ht.1.1.1 ht.1.1.2 hAC,hfirst,ht.1.2⟩
  have htime : t ≤ outerExitTime E v T := by
    unfold outerExitTime
    apply le_csInf (show (Icc (0:ℝ) T ∩ v ⁻¹' Eᶜ).Nonempty from ⟨T,⟨⟨hT,le_rfl⟩,hex⟩⟩)
    intro s hs
    exact ht.2 ⟨hs.1,fun hd => hs.2 (hsub hd)⟩
  exact hshort.trans (lintegral_mono_set (Ioc_subset_Ioc_right htime))

theorem model_box_buffer_in_outer {D E : Set Plane} {d : Plane → ℝ} {p : Plane} {M : ℝ}
    (hD : IsOpen D) (hsub : D ⊆ E) (hb : HasACBuffer D d p M) : HasACBuffer E d p M := by
  intro T v hExit
  obtain ⟨hT,hzero,hAC,_,hex⟩ := hExit
  have htime : outerExitTime E v T ≤ T :=
    csInf_le ⟨0,fun t (ht : t ∈ Icc (0:ℝ) T ∩ v ⁻¹' Eᶜ) => ht.1.1⟩ ⟨⟨hT,le_rfl⟩,hex⟩
  exact (model_box_buffer_to_outer_exit hD hsub hb v hT hzero hAC hex).trans
    (lintegral_mono_set (Ioc_subset_Ioc_right htime))

theorem isClosed_buffer_from_uniform_open_ball {A E : Set Plane} {d : Plane → ℝ} {M ρ : ℝ}
    (hρ : 0 < ρ) (hA : ∀ p ∈ A, ∀ q ∈ ball p ρ, q ∈ E ∧ HasACBuffer E d q M) :
    ∀ p ∈ closure A, p ∈ E ∧ HasACBuffer E d p M := by
  intro p hp
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp hp ρ hρ
  exact hA q hq p (by simpa [mem_ball,dist_comm] using hd)

def modelCenterChart (a : ℝ) (p q : Plane) : Plane := (q.1-p.1-a*(q.2-p.2),q.2-p.2)

theorem modelCenterChart_hasFDerivAt (a : ℝ) (p q : Plane) :
    HasFDerivAt (modelCenterChart a p)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ)-a • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const p.1).sub
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const p.2).const_mul a)).prodMk
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const p.2)

theorem modelCenterChart_dist_le (a : ℝ) (p q r : Plane) :
    dist (modelCenterChart a p q) (modelCenterChart a p r) ≤ (1+|a|)*dist q r := by
  have h₁ : |q.1-r.1| ≤ dist q r := by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have h₂ : |q.2-r.2| ≤ dist q r := by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right _ _
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |(q.1-p.1-a*(q.2-p.2))-(r.1-p.1-a*(r.2-p.2))| |(q.2-p.2)-(r.2-p.2)| ≤ _
  rw [show (q.1-p.1-a*(q.2-p.2))-(r.1-p.1-a*(r.2-p.2))=(q.1-r.1)-a*(q.2-r.2) by ring,
    show (q.2-p.2)-(r.2-p.2)=q.2-r.2 by ring]
  apply max_le
  · have h := abs_sub (q.1-r.1) (a*(q.2-r.2))
    rw [abs_mul] at h
    nlinarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ (abs_nonneg a)]
  · exact h₂.trans (le_mul_of_one_le_left dist_nonneg (by linarith [abs_nonneg a]))

theorem original_model_chart_has_local_buffer (γ R M a : ℝ) (hM : 0 ≤ M)
    (η : Plane → ℝ) (he : ∀ q ∈ ball (0 : Plane) R, |η q| ≤ 1)
    (d : Plane → ℝ) (p : Plane)
    (hd : ∀ q, modelCenterChart a p q ∈ modelCarrier γ R →
      d q = a+actualSlope γ η (modelCenterChart a p q))
    (q : Plane) (hq : ‖originalNullCartesianParameters γ (modelCenterChart a p q)‖+M ≤ R) :
    HasACBuffer ((modelCenterChart a p) ⁻¹' modelCarrier γ R) d q M := by
  intro T v hExit
  obtain ⟨hT,hzero,hAC,hpre,hout⟩ := hExit
  let w := fun t => modelCenterChart a p (v t)
  have hwAC : ACPath w T := by
    obtain ⟨g,hg,hgn,h⟩ := hAC
    have hL : 0 ≤ 1+|a| := by positivity
    refine ⟨fun t => (1+|a|)*g t,hg.const_mul _,fun t => mul_nonneg hL (hgn t),?_⟩
    intro b hb c hc hbc
    rw [intervalIntegral.integral_const_mul]
    exact (modelCenterChart_dist_le a p (v b) (v c)).trans (mul_le_mul_of_nonneg_left (h b hb c hc hbc) hL)
  have hwE : ACFirstExit (modelCarrier γ R) (modelCenterChart a p q) T w :=
    ⟨hT,by simp [w,hzero],hwAC,hpre,hout⟩
  have hb := original_model_box_has_buffer γ R M hM η he (actualSlope γ η) (fun _ _ => rfl)
    (modelCenterChart a p q) hq T w hwE
  apply hb.trans_eq
  apply lintegral_congr_ae
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ACPath_ae_differentiable hT hAC,ae_restrict_mem measurableSet_Ioo] with t ht hi
  have hh := hd (v t) (hpre t ⟨hi.1.le,hi.2⟩)
  have hder : deriv w t = _ :=
    ((modelCenterChart_hasFDerivAt a p (v t)).comp_hasDerivAt t ht.hasDerivAt).deriv
  unfold coframeSpeed
  rw [hder,hh]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change ENNReal.ofReal (|(deriv v t).1-a*(deriv v t).2-actualSlope γ η (w t)*(deriv v t).2|+
    |(deriv v t).2|) = ENNReal.ofReal (|(deriv v t).1-(a+actualSlope γ η (w t))*(deriv v t).2|+
    |(deriv v t).2|)
  rw [show (deriv v t).1-a*(deriv v t).2-actualSlope γ η (w t)*(deriv v t).2 =
    (deriv v t).1-(a+actualSlope γ η (w t))*(deriv v t).2 by ring]

theorem original_model_chart_buffer_to_outer_exit (γ R M a : ℝ) (hM : 0 ≤ M)
    (η : Plane → ℝ) (he : ∀ q ∈ ball (0 : Plane) R, |η q| ≤ 1)
    (d : Plane → ℝ) (p : Plane) (E : Set Plane)
    (hsub : (modelCenterChart a p) ⁻¹' modelCarrier γ R ⊆ E)
    (hd : ∀ q, modelCenterChart a p q ∈ modelCarrier γ R →
      d q = a+actualSlope γ η (modelCenterChart a p q))
    (q : Plane) (hq : ‖originalNullCartesianParameters γ (modelCenterChart a p q)‖+M ≤ R)
    {T : ℝ} (v : ℝ → Plane) (hT : 0 ≤ T) (hzero : v 0 = q) (hAC : ACPath v T) (hex : v T ∉ E) :
    ENNReal.ofReal M ≤ acLength d v (outerExitTime E v T) := by
  apply model_box_buffer_to_outer_exit _ hsub
    (original_model_chart_has_local_buffer γ R M a hM η he d p hd q hq) v hT hzero hAC hex
  exact (modelCarrier_isOpen γ R).preimage
    (continuous_iff_continuousAt.mpr fun w => (modelCenterChart_hasFDerivAt a p w).continuousAt)

theorem model_chart_unit_tube (p q : Plane) (γ H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hγ : |γ| ≤ H) (hq : q ∈ ball p (1/(1+H))) :
    ‖originalNullCartesianParameters γ (q-p)‖+M < 20*(1+M) := by
  have hH' : 0 < 1+H := by linarith
  let w := q-p
  have hw : ‖w‖ < 1/(1+H) := by simpa [w,mem_ball,dist_eq_norm] using hq
  have hwin : ‖w‖ ≤ 1 := hw.le.trans (by apply (div_le_iff₀ hH').mpr; linarith)
  have h₁ : |w.1| ≤ 1 := (le_max_left _ _).trans hwin
  have h₂ : |w.2| ≤ 1/(1+H) := (le_max_right _ _).trans hw.le
  have h₂' : |w.2| ≤ 1 := (le_max_right _ _).trans hwin
  have hγt : |γ*w.2| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ H*(1/(1+H)) := mul_le_mul hγ h₂ (abs_nonneg _) (by linarith)
      _ ≤ 1 := by rw [mul_one_div]; exact (div_le_iff₀ hH').mpr (by linarith)
  have hγt₂ : |γ*w.2^2/2| ≤ (1:ℝ)/2 := by
    rw [pow_two,← mul_assoc,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul hγt h₂' (abs_nonneg w.2) zero_le_one) (by norm_num)
  have hs : |(originalNullCartesianParameters γ w).1| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith only [h₁,hγt₂] : |w.1|+|γ*w.2^2/2| ≤ 2)
  have ht : |(originalNullCartesianParameters γ w).2| ≤ 2 := h₂'.trans (by norm_num)
  have hbox : ‖originalNullCartesianParameters γ w‖ ≤ 2 := max_le hs ht
  linarith only [hbox,hM]

theorem model_center_chart_unit_tube (p q : Plane) (γ H M a : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hγ : |γ| ≤ H) (ha : |a| ≤ H) (hq : q ∈ ball p ((1/(1+H))/(1+H))) :
    ‖originalNullCartesianParameters γ (modelCenterChart a p q)‖+M < 20*(1+M) := by
  have hP : 0 < 1+H := by linarith
  have hq' : dist q p < (1/(1+H))/(1+H) := hq
  have hL : 0 ≤ 1+|a| := by positivity
  have hL' : (1+|a|)*dist q p ≤ (1+H)*dist q p := by
    exact mul_le_mul_of_nonneg_right (add_le_add_left ha _) dist_nonneg
  have hdist := (modelCenterChart_dist_le a p q p).trans hL'
  have hp : modelCenterChart a p p = 0 := by simp [modelCenterChart]
  rw [hp] at hdist
  have hh : modelCenterChart a p q ∈ ball (0 : Plane) (1/(1+H)) :=
    hdist.trans_lt (by simpa only [mul_comm (1+H)] using (lt_div_iff₀ hP).mp hq')
  simpa using model_chart_unit_tube 0 (modelCenterChart a p q) γ H M hH hM hγ hh

end PaperI.FullParentCore
