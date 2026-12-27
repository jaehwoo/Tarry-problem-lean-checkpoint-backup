import YControl
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

variable {Q : ℝ}

structure Step (H Q s : ℝ) : Prop where
  pos : 0 < s
  lo : H ≤ 2*Q*s
  hi : Q*s ≤ 4*H

theorem Step.fits (t : Step H Q s) (hb : 8 ≤ B) (_hh : 1 ≤ H) (hq : B^8 ≤ Q) :
    s*4 ≤ H/2 ∧ 8*s*B^2 ≤ B⁻¹*H := by
  have b : 1 ≤ B := by linarith
  have q : 32*B^3 ≤ Q := calc
    _ ≤ B^2*B^3 := mul_le_mul_of_nonneg_right
      ((by norm_num : (32:ℝ) ≤ 8^2).trans (pow_le_pow_left₀ (by norm_num) hb _)) (by positivity)
    _ = B^5 := by ring
    _ ≤ _ := (pow_le_pow_right₀ b (by decide)).trans hq
  have hp := mul_le_mul_of_nonneg_right q t.pos.le
  constructor
  · have hm : 32 ≤ Q := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ b)).trans q
    linarith only [mul_le_mul_of_nonneg_right hm t.pos.le,t.hi]
  · rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith only [hp,t.hi]

theorem Step.axis (t : Step H Q s) (hq : 8 ≤ Q) (hh : 1 ≤ H)
    (hs : |w| = s) (hl : 2*Q ≤ L) : AxisBounds L H w := by
  constructor
  · rw [hs]
    exact t.lo.trans (mul_le_mul_of_nonneg_right hl t.pos.le)
  · rw [hs]
    have h := mul_le_mul_of_nonneg_right hq t.pos.le
    linarith only [t.hi,h,t.pos,hh,mul_le_mul_of_nonneg_right
      (show 1 ≤ L by linarith) (zero_le_one.trans hh)]

theorem d_spacing {d : ℝ} (hh : 1 ≤ H) (hq : 0 < Q)
    (hd : Width H V d) (hv : V ≤ 4*(H*|d|)) (σ : ℝ) :
    ∃ s, Step H Q s ∧ σ*s*d = σ*GridSign d*(V/Q) := by
  have hp : 0 < H*|d| := by linarith [hd.base]
  have h := pos_of_mul_pos_right hp (zero_le_one.trans hh)
  have hv' := zero_lt_one.trans_le hd.base
  refine ⟨V/Q/|d|,⟨by positivity,?_,?_⟩,?_⟩
  · have he : 2*Q*(V/Q/|d|) = 2*V/|d| := by field_simp;ring
    rw [he,le_div_iff₀ h]
    linarith [hd.low]
  · rw [← mul_div_assoc,mul_div_cancel₀ V hq.ne',div_le_iff₀ h]
    linarith only [hv]
  · have he : GridSign d * |d| = d := by
      unfold GridSign
      split
      · next h => rw [one_mul,abs_of_nonneg h]
      next h => rw [abs_of_neg (lt_of_not_ge h)];ring
    calc
      _ = σ*(V/Q/|d|)*(GridSign d * |d|) := by rw [he]
      _ = _ := by field_simp;ring

theorem e_spacing {d f : ℝ} (hh : 1 ≤ H) (hq : 0 < Q)
    (hd : |d| ≤ 1/2) (hf : |f| ≤ 1/4) (σ : ℝ) :
    ∃ s, Step H Q s ∧ σ*s*(1+d*f) = σ*(H/Q) := by
  have h : |d*f| ≤ 1/2*(1/4) := by
    rw [abs_mul]
    exact mul_le_mul hd hf (abs_nonneg _) (by norm_num)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp : 0 < 1+d*f := by linarith
  refine ⟨H/Q/(1+d*f),⟨by positivity,?_,?_⟩,?_⟩
  · rw [mul_assoc,← mul_div_assoc,mul_div_cancel₀ H hq.ne',← mul_div_assoc,le_div_iff₀ hp]
    nlinarith
  · rw [← mul_div_assoc,mul_div_cancel₀ H hq.ne',div_le_iff₀ hp]
    nlinarith
  · rw [mul_assoc,div_mul_cancel₀ _ hp.ne']

#print axioms Step.fits
#print axioms Step.axis
#print axioms d_spacing
#print axioms e_spacing
end PaperII.YChart

