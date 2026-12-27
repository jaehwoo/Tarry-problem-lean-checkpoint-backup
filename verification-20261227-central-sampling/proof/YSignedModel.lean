import YSignedAxes

/-! I1658 and II1037. The exact starred displacement may vanish
in the mixed branch. Positivity is used only for the cubic branch. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart (AxisBounds Model signed_threshold)
open PaperII.DChart (Span)
open scoped Classical
namespace PaperII.YChart.Swap

variable {B C θ H W w β X Y Z f u m a : ℝ}

theorem Axes.signed (h : Axes B θ W m w β f u a X Y Z)
    (hB : 256 ≤ B) (hC : 1 ≤ C) (hc : C^3 ≤ B)
    (hH : 0 < H) (hW : 0 < W)
    (hw : |w| ≤ θ*H) (hw' : θ*H ≤ C*|w|)
    (hb : |β| ≤ C) (hb' : 1 ≤ C*|β|)
    (hg : Span C H f W) (hu : Span C H u m) (ha : Branch B (m*W) a θ) :
    (a=0 → AxisBounds (B^60) H X ∧ ∀ Δ : ℝ,
      Δ*2^42*(B^60)^190 ≤ H^51*W^9 → Δ*2^42 ≤ |Model.Md.factor X Y Z|) ∧
    (a=1 → 0 < m ∧ AxisBounds (B^60) (H*m*W) X ∧ ∀ Δ : ℝ,
      Δ*2^42*(B^60)^190 ≤ H^52*m^24*W^33 → Δ*2^42 ≤ |Model.Cd.factor X Y Z|) ∧
    AxisBounds (B^60) (H*W) Y ∧ AxisBounds (B^60) W Z := by
  have h1 : 1 ≤ B := by linarith
  have hcb : C ≤ B := (le_self_pow₀ hC (by norm_num)).trans hc
  have h60 : 1 ≤ B^60 := one_le_pow₀ h1
  obtain ⟨ht,hl⟩ := ha.step hB
  have ht' : θ ≤ 1 := hl.trans ((div_le_one (by positivity : 0 < B^9)).mpr (one_le_pow₀ h1))
  have ht₀ : 1/B^18 ≤ θ := by
    rcases ha with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
    · exact one_div_le_one_div_of_le (by positivity : 0 < B^9)
        (pow_le_pow_right₀ h1 (by norm_num : 9 ≤ (18:ℕ)))
    · exact le_rfl
  have haxis := step_axis hB (X:=H) hH.le ht ht' ht₀
    (hw.trans (le_mul_of_one_le_left (by positivity) h1))
    (hw'.trans (mul_le_mul_of_nonneg_right hcb (abs_nonneg _)))
  have hz : AxisBounds (B^60) W Z := by
    obtain ⟨h₀,h₁⟩ := anchored hC hc hH ht hw hw'
      (show |(1:ℝ)| ≤ C by simpa using hC) (by simpa using hC) hg
    simp only [mul_one] at h₀ h₁
    rw [h.yz.2]
    exact widen_axes h1 hW.le (by norm_num) (step_axis hB hW.le ht ht' ht₀ h₀ h₁)
  have hy : AxisBounds (B^(19+19)) (H*W) Y := by
    obtain ⟨h₀,h₁⟩ := anchored hC hc hH ht hw hw' hb hb' hg
    have hy : Y = w*(w*β*f) := by rw [h.yz.1,h.yz.2];ring
    rw [hy]
    exact multiply_axes h1 hH.le hW.le haxis (step_axis hB hW.le ht ht' ht₀ h₀ h₁)
  have hy60 : AxisBounds (B^60) (H*W) Y :=
    widen_axes h1 (by positivity) (by norm_num) hy
  refine ⟨?_,?_,hy60,hz⟩
  · intro h₀
    have hnear := h.drift
    rw [h₀,sub_zero] at hnear
    have hx : AxisBounds (B^60) H X := widen_axes h1 hH.le (by norm_num)
      (near_axis hB haxis h.nonzero.1 hnear)
    exact ⟨hx,fun _ hΔ => (signed_threshold .Md hH one_pos one_pos hW h60 hx hy60 hz hΔ).2.2.2⟩
  intro h₀
  have hm : 0 < m := by
    rcases ha with ⟨_,_,hx⟩|⟨h',_,_⟩
    · exact pos_of_mul_pos_left ((by unfold cutoff;positivity : 0 < cutoff B).trans_le hx) hW.le
    · linarith
  obtain ⟨h₂,h₃⟩ := anchored hC hc hH ht hw hw' hb hb' hu
  have hk := step_axis hB hm.le ht ht' ht₀ h₂ h₃
  have hnear := h.shear
  rw [h₀] at hnear
  have hmid := multiply_axes h1 hm.le (by positivity : 0 ≤ H*W) hk hy
  have hx : AxisBounds (B^60) (H*m*W) X := by
    rw [show H*m*W = m*(H*W) by ring]
    exact widen_axes h1 (by positivity) (by norm_num)
      (near_axis hB hmid h.nonzero.1 hnear)
  exact ⟨hm,hx,fun _ hΔ => (signed_threshold .Cd hH hm one_pos hW h60 hx hy60 hz hΔ).2.2.2⟩

#print axioms Axes.signed

end PaperII.YChart.Swap
