import AdaptiveTest

/-! II593. Convert the snapped-center displacement to the precise
hypothesis and error estimate of II276–281. -/
noncomputable section
namespace PaperII.Adaptive

/-- The numerator N can vanish. No step divides by the cubic norm. -/
theorem displacement {b c A θ s η N d : ℝ} (hb : 0 < b) (hA : 0 < A)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hs : 0 < s) (hη : 0 < η) (hN : 0 ≤ N)
    (h₀ : 4*b ≤ c) (h₁ : 4*A*b ≤ 1) (hd : d ≤ 4*θ*(b*s/(η+N))) :
    d ≤ c*s/(η+N) ∧ A*N/s*d ≤ θ := by
  have hden : 0 < η + N := by positivity
  constructor
  · refine hd.trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hden.le
    calc
      _ ≤ 4*1*(b*s) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ' (by norm_num)) (by positivity)
      _ = 4*b*s := by ring
      _ ≤ c*s := mul_le_mul_of_nonneg_right h₀ hs.le
  · calc
      _ ≤ A*N/s*(4*θ*(b*s/(η+N))) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (4*A*b)*(N/(η+N))*θ := by field_simp; ring
      _ ≤ 1*1*θ := by
        have : N/(η+N) ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_left hη.le)
        gcongr
      _ = θ := by simp

#print axioms displacement
end PaperII.Adaptive
