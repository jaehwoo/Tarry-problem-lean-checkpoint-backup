import ThinGaussInterior
import PaperILean.CorridorBandModelPacking
import PaperILean.ShortProjectionCapsPacking

/-! The affine segment need not be known in advance to lie in the outer
domain. Apply its speed estimate up to the first exit from the certified
box. Removing the final point in the length integral is essential. -/
noncomputable section
namespace PaperI.Incidence.LocalModel
open Set MeasureTheory BoundedCharacteristic CorridorBands ShortProjectionCaps FullParentCore
open scoped ENNReal

def segment (p q : Plane) (t : ℝ) := p + t • (q-p)

theorem seg_ac (p q : Plane) (T : ℝ) : ACPath (segment p q) T := by
  refine ⟨fun _ => ‖q-p‖,intervalIntegrable_const,fun _ => norm_nonneg _,?_⟩
  intro s _ t _ hst
  unfold segment
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst),intervalIntegral.integral_const,smul_eq_mul]

theorem seg_deriv (p q : Plane) (t : ℝ) : deriv (segment p q) t = q-p := by
  simpa only [segment,one_smul] using (((hasDerivAt_id' t).smul_const (q-p)).const_add p).deriv

theorem seg_speed {p q : Plane} {d : Plane → ℝ} {H w t : ℝ}
    (hu : |q.1-p.1-d p*(q.2-p.2)| ≤ w) (hv : |q.2-p.2| ≤ w)
    (hw : (H+2)*w ≤ 1/2) (hd : |d (segment p q t)-d p| ≤ H) :
    coframeSpeed d (segment p q) t ≤ 1/2 := by
  rw [coframeSpeed,seg_deriv,Prod.fst_sub,Prod.snd_sub]
  have hm : |(d (segment p q t)-d p)*(q.2-p.2)| ≤ H*w := by
    rw [abs_mul]
    exact mul_le_mul hd hv (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [show q.1-p.1-d (segment p q t)*(q.2-p.2) =
    q.1-p.1-d p*(q.2-p.2)-(d (segment p q t)-d p)*(q.2-p.2) by ring]
  refine le_trans (add_le_add (abs_sub _ _) le_rfl) ?_
  linarith only [hm,hu,hv,hw]

theorem short_length {d : Plane → ℝ} {γ : ℝ → Plane} {T : ℝ} (hT : T ≤ 1)
    (h : ∀ t ∈ Ioo 0 T, coframeSpeed d γ t ≤ 1/2) :
    acLength d γ T < ENNReal.ofReal 1 := by
  rw [acLength,← restrict_Ioo_eq_restrict_Ioc]
  refine lt_of_le_of_lt (setLIntegral_mono' (g:=fun _ => ENNReal.ofReal (1/2))
    measurableSet_Ioo (fun t ht => ENNReal.ofReal_le_ofReal (h t ht))) ?_
  rw [setLIntegral_const,Real.volume_Ioo,sub_zero]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hT) (zero_le _)) ?_
  rw [ENNReal.ofReal_one,mul_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr (by norm_num) |>.trans_eq
    ENNReal.ofReal_one

theorem short_segment {D E : Set Plane} {d : Plane → ℝ} {p q : Plane}
    {M : ℝ} (hD : IsOpen D) (hsub : D ⊆ E)
    (hb : HasACBuffer D d p M) (hM : 1 ≤ M)
    (hs : ∀ t, segment p q t ∈ D → coframeSpeed d (segment p q) t ≤ 1/2) :
    IntrinsicReach E d p q 1 := by
  let γ := segment p q
  have hzero : γ 0 = p := by simp [γ,segment]
  have hac : ACPath γ 1 := seg_ac p q _
  have hstay : MapsTo γ (Icc 0 1) D := by
    intro s hS
    by_contra hnot
    let U := Icc (0:ℝ) 1 ∩ γ ⁻¹' Dᶜ
    have hu : U.Nonempty := ⟨s,hS,hnot⟩
    have hc : IsClosed U := (acPath_continuousOn_original zero_le_one hac).preimage_isClosed_of_isClosed
      isClosed_Icc hD.isClosed_compl
    obtain ⟨b,hb',hfirst⟩ := (isCompact_Icc.of_isClosed_subset hc inter_subset_left).exists_isLeast hu
    have hpre : ∀ t ∈ Ico 0 b, γ t ∈ D := by
      intro t ht
      by_contra hno
      exact (not_le_of_gt ht.2) (hfirst ⟨⟨ht.1,ht.2.le.trans hb'.1.2⟩,hno⟩)
    have hlen := hb b γ ⟨hb'.1.1,hzero,acPath_restrict_original hb'.1.1 hb'.1.2 hac,hpre,hb'.2⟩
    exact (not_lt.mpr ((ENNReal.ofReal_le_ofReal hM).trans hlen))
      (short_length hb'.1.2 fun t ht => hs t (hpre t ⟨ht.1.le,ht.2⟩))
  refine ⟨1,zero_le_one,γ,hac,hzero,?_,hstay.mono_right hsub,
    short_length le_rfl (fun t ht => hs t (hstay ⟨ht.1.le,ht.2.le⟩))⟩
  simp [γ,segment]

#print axioms short_segment
end PaperI.Incidence.LocalModel
