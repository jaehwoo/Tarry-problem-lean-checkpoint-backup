import AMesh

/-! II982–1054. These are the normalized scalar prices after the
specified determinant gains and net cardinalities. Interchange retains
the exact nonnegative displacement t, called u_* in the paper. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

namespace Central
variable {H U V W B t : ℝ}

def mixed (H U V W : ℝ) :=
  (H^51)⁻¹ * (H^2*U*V^2*W*max U W)^3

def linear (H U V : ℝ) :=
  (H^37*U^24*V^11)⁻¹ * (H^3*U^3)^3

def chain (U V W : ℝ) :=
  (U^29*V^43*W^27)⁻¹ * (U^3*V^3*W^3)^2

def swapMixed (H U V W : ℝ) :=
  (H^51*W^9)⁻¹ * (H*U^2*V^2*W^3)^3

def swapCubic (H U V W t : ℝ) :=
  (H^52*t^24*W^33)⁻¹ * (H*U^2*V^2*W^3)^3

theorem mixed_price (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) (h₂ : V*W ≤ B*H) :
    let M := max U W
    mixed H U V W = (H^45)⁻¹ * U^3*V^6*W^3*M^3 ∧
    mixed H U V W ≤ B^9 * (H^36)⁻¹ := by
  intro M
  have h := zero_lt_one.trans_le hH
  have hM : 1 ≤ M := hu.trans (le_max_left _ _)
  have h₃ : V*M ≤ B*H := by
    unfold M
    rw [mul_max_of_nonneg _ _ (zero_le_one.trans hv),mul_comm V U]
    exact max_le h₁ h₂
  have h₄ : M ≤ B*H := (le_mul_of_one_le_left (zero_le_one.trans hM) hv).trans h₃
  have he : mixed H U V W = (H^45)⁻¹ * U^3*V^6*W^3*M^3 := by
    unfold mixed M
    field_simp
    ring
  refine ⟨he,?_⟩
  calc
    _ = (H^45)⁻¹ * (V*U)^3*(V*W)^3*M^3 := by rw [he]; ring
    _ ≤ (H^45)⁻¹ * (B*H)^3*(B*H)^3*(B*H)^3 := by
      have h₁' : V*U ≤ B*H := by rw [mul_comm]; exact h₁
      have hbh := (zero_lt_one.trans_le hM).trans_le h₄
      gcongr
    _ = _ := by field_simp; ring

theorem linear_price (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (h₁ : H ≤ U*V) :
    linear H U V = (H^28)⁻¹ * (U^15)⁻¹ * (V^11)⁻¹ ∧
    linear H U V ≤ (H^39)⁻¹ := by
  have h := zero_lt_one.trans_le hH
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have he : linear H U V = (H^28)⁻¹ * (U^15)⁻¹ * (V^11)⁻¹ := by
    unfold linear
    field_simp
    ring
  refine ⟨he,?_⟩
  rw [he,← mul_inv,← mul_inv]
  apply inv_anti₀ (by positivity)
  calc
    _ = H^28*H^11 := by ring
    _ ≤ H^28*(U*V)^11 := by gcongr
    _ = H^28*U^11*V^11 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) (by positivity))
      (by positivity)

theorem chain_price (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : H ≤ V*W) :
    chain U V W = (U^23)⁻¹ * (V^37)⁻¹ * (W^21)⁻¹ ∧
    H^44*(V^7)⁻¹ ≤ U^23*V^37*W^21 ∧ chain U V W ≤ (H^37)⁻¹ := by
  have h := zero_lt_one.trans_le hH
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have he : chain U V W = (U^23)⁻¹ * (V^37)⁻¹ * (W^21)⁻¹ := by
    unfold chain
    field_simp
    ring
  refine ⟨he,?_,?_⟩
  · calc
      _ = H^23 * H^21 * (V^7)⁻¹ := by ring
      _ ≤ (U*V)^23 * (V*W)^21 * (V^7)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ h.le h₁ 23) (pow_le_pow_left₀ h.le h₂ 21)
            (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp; ring
  · rw [he,← mul_inv,← mul_inv]
    apply inv_anti₀ (by positivity)
    calc
      _ = H^16*H^21 := by ring
      _ ≤ (U*V)^16*(V*W)^21 :=
        mul_le_mul (pow_le_pow_left₀ h.le h₁ 16) (pow_le_pow_left₀ h.le h₂ 21)
          (by positivity) (by positivity)
      _ = U^16*V^37*W^21 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by decide)) (by positivity))
        (by positivity)

#print axioms mixed_price
#print axioms linear_price
#print axioms chain_price
end Central
end PaperII.AChart
