import ThinGaussBands

/-! An absolute bound needed only at a fixed fiber. The radius that
puts a projected closure point inside the model box may depend on T. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric Filter MeasureTheory BoundedCharacteristic
open scoped Topology ENNReal Classical

theorem model_entry {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H)
    {a : Frame} {γ : ℝ} (ha : |a 3| ≤ T) (hγ : |γ| ≤ H)
    {p : Plane} (hp : dist p (tangentPoint a) < 1/(2+T+H)) :
    ‖originalFrameModelParameters γ a p‖ < 1 := by
  let r := 1/(2+T+H)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2+T+H)).mpr (by linarith)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hp
  have hs : |p.1-a 4| ≤ r := hp.1.le
  have ht : |p.2-a 5| < r := hp.2
  have hd : |a 3*(p.2-a 5)| ≤ T*r := by
    rw [abs_mul]
    exact mul_le_mul ha ht.le (abs_nonneg _) hT
  have ht2 : |(p.2-a 5)^2| ≤ r := by
    rw [abs_pow,pow_two]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht.le.trans hr1)).trans ht.le
  have hg : |γ*(p.2-a 5)^2/2| ≤ H*r := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul hγ ht2 (abs_nonneg _) hH)
  have he : (2+T+H)*r = 1 := mul_one_div_cancel (by linarith)
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  refine ⟨?_,ht.trans_le hr1⟩
  change |p.1-a 4-a 3*(p.2-a 5)-γ*(p.2-a 5)^2/2| < 1
  exact (abs_sub _ _).trans_lt ((add_le_add ((abs_sub _ _).trans (add_le_add hs hd)) hg).trans_lt
    (by linarith only [he,hr]))

theorem outer_buffer {D E : Set Plane} {d : Plane → ℝ} {p : Plane} {M : ℝ}
    (hD : IsOpen D) (hsub : D ⊆ E) (hbuf : HasACBuffer D d p M) : HasACBuffer E d p M := by
  intro T γ hγ
  obtain ⟨hT,hzero,hac,_,hex⟩ := hγ
  let U : Set ℝ := Icc 0 T ∩ γ ⁻¹' Dᶜ
  have hU : U.Nonempty := ⟨T,⟨⟨hT,le_rfl⟩,fun h => hex (hsub h)⟩⟩
  have hclosed : IsClosed U := (acPath_continuousOn_original hT hac).preimage_isClosed_of_isClosed
    isClosed_Icc hD.isClosed_compl
  obtain ⟨b,hb,hfirst⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast hU
  have hpre : ∀ t∈Ico 0 b, γ t∈D := by
    intro t ht
    by_contra hnot
    exact (not_le_of_gt ht.2) (hfirst ⟨⟨ht.1,ht.2.le.trans hb.1.2⟩,hnot⟩)
  have hlength := hbuf b γ ⟨hb.1.1,hzero,acPath_restrict_original hb.1.1 hb.1.2 hac,hpre,hb.2⟩
  exact hlength.trans (lintegral_mono_set (Ioc_subset_Ioc_right hb.1.2))

#print axioms model_entry
#print axioms outer_buffer
end PaperI.FullParentCore.Planar
