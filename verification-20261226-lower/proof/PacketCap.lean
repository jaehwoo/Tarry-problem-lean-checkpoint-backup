import PacketOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The fixed long-coordinate layer in S673. The large m₁ is
multiplied by τ before bounding it. -/
noncomputable section
open Matrix
namespace PaperI.PlanarPacket

theorem cap_increment {τ B r a b u ω : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (h1 : r ≤ 1)
    (ha : |τ*a| ≤ B) (hb : |b| ≤ B) (hu : |u| ≤ r) (hω : |ω| ≤ r) :
    ∀ i, |(planarNormalizedOrbitMatrix τ ω *ᵥ ![a+u,b] - ![a,b]) i| ≤ (2*B+1)*r := by
  have hm : |τ*ω| ≤ r := by
    rw [abs_mul,abs_of_pos hτ]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hω
  have hs : |Real.sin (τ*ω)| ≤ |τ*ω| := Real.abs_sin_le_abs
  have hc : |Real.cos (τ*ω) - 1| ≤ |τ*ω| := by
    rw [abs_le]
    have h := Real.one_sub_sq_div_two_le_cos (x := τ*ω)
    have h' : |τ*ω|^2 ≤ |τ*ω| := by
      exact sq_le (abs_nonneg _) (hm.trans h1)
    rw [sq_abs] at h'
    constructor <;> linarith [Real.cos_le_one (τ*ω),abs_nonneg (τ*ω)]
  have hx : |τ*ω| * |a| ≤ B*r := by
    rw [abs_mul,abs_of_pos hτ,show τ * |ω| * |a| = τ * |a| * |ω| by ring]
    rw [abs_mul,abs_of_pos hτ] at ha
    exact mul_le_mul ha hω (abs_nonneg _) hB
  have hc1 : |(Real.cos (τ*ω)-1)*a| ≤ B*r := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans hx
  have hc2 : |Real.cos (τ*ω)*u| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hu
  have hc3 : |-(τ⁻¹ * Real.sin (τ*ω))*b| ≤ B*r := by
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos (inv_pos.mpr hτ),mul_comm]
    have hsin : τ⁻¹ * |Real.sin (τ*ω)| ≤ r := by
      rw [inv_mul_le_iff₀ hτ]
      rw [abs_mul,abs_of_pos hτ] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left hω hτ.le)
    exact mul_le_mul hb hsin (by positivity) hB
  have ht1 : |τ*Real.sin (τ*ω)*a| ≤ B*r := by
    rw [abs_mul,abs_mul,abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) ht).trans hs) (abs_nonneg _)).trans hx
  have ht2 : |τ*Real.sin (τ*ω)*u| ≤ r := by
    rw [abs_mul,abs_mul,abs_of_pos hτ]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ ht (abs_nonneg _) (hs.trans (hm.trans h1)))).trans hu
  have ht3 : |(Real.cos (τ*ω)-1)*b| ≤ B*r := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul hb (hc.trans hm) (abs_nonneg _) hB
  rw [Fin.forall_fin_two]
  constructor <;> simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      planarNormalizedOrbitMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one]
  · rw [abs_le]
    rw [abs_le] at hc1 hc2 hc3
    constructor <;> linarith
  · rw [abs_le]
    rw [abs_le] at ht1 ht2 ht3
    constructor <;> linarith

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.cap_increment
