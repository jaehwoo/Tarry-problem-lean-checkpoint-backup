import YFrames
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

variable {H U V W B L A Z T t : ℝ}

private theorem inflated {x y : ℝ} (hB : 8 ≤ B)
    (hy : 0 ≤ y) (hx : x ≤ B*y) : y+x ≤ B^2*y := by
  have h : 1+B ≤ B^2 := by nlinarith
  linarith only [hx,mul_le_mul_of_nonneg_right h hy]

private theorem inflated3 {x y z : ℝ} (hB : 8 ≤ B)
    (hy : 0 ≤ y) (hx : x ≤ B*y) (hz : z ≤ B*y) : x+y+z ≤ B^2*y := by
  have h : B+1+B ≤ B^2 := by nlinarith
  linarith only [hx,hz,mul_le_mul_of_nonneg_right h hy]

private theorem mixed_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) :
    fullCost H U V W .mixed ≤ B^8 * sliceCost H U V W .mixed := by
  let M := max U W
  have hb : 1 ≤ B := by linarith
  have hm : 1 ≤ M := hu.trans (le_max_left _ _)
  have hR := inflated hB (by positivity) h₁
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*M) := by
    have hU : U ≤ M := le_max_left _ _
    have hW : W ≤ M := le_max_right _ _
    have hx : U*V*W ≤ B*H*M := mul_le_mul h₁ hW (by positivity) (by positivity)
    have h : 2+B ≤ B^2 := by nlinarith
    linarith only [hx,mul_le_mul_of_nonneg_left (add_le_add hU hW) (show 0 ≤ H by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ H*M by positivity)]
  calc
    _ ≤ U*(B^2*H)*(B^2*(H*M))*V*W*V := by
      simp only [fullCost]
      gcongr
    _ = B^4 * sliceCost H U V W .mixed := by simp only [sliceCost,M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide))
      (by simp only [sliceCost]; positivity)

private theorem chain_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : H ≤ V*W) :
    fullCost H U V W .chain ≤ B^8 * sliceCost H U V W .chain := by
  have hb : 1 ≤ B := by linarith
  have hR : H+U*V ≤ 2*(U*V) := by linarith only [h₁]
  have hS : H*(U+W)+U*V*W ≤ 3*(U*V*W) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ W),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ U)]
  have hE : H+V*W ≤ 2*(V*W) := by linarith only [h₂]
  calc
    _ ≤ U*(2*(U*V))*(3*(U*V*W))*(2*(V*W))*W := by simp only [fullCost]; gcongr
    _ = 12 * sliceCost H U V W .chain := by simp only [sliceCost]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((by norm_num : (12:ℝ) ≤ 8^8).trans (pow_le_pow_left₀ (by norm_num) hB _))
      (by simp only [sliceCost]; positivity)

private theorem linear_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : V*W ≤ B*H) :
    fullCost H U V W .linear ≤ B^8 * sliceCost H U V W .linear := by
  have hb : 1 ≤ B := by linarith
  have hR : H+U*V ≤ 2*(U*V) := by linarith only [h₁]
  have hE := inflated hB (by positivity) h₂
  have hF : W ≤ B*(H/V) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact h₂
  have hu' : U*V*W ≤ B*(H*U) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U by positivity)]
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*U) := by
    rw [mul_add,add_comm (H*U)]
    exact inflated3 hB (by positivity)
      ((mul_le_mul_of_nonneg_right h₁ (show 0 ≤ W by positivity)).trans hu') hu'
  calc
    _ ≤ U*(2*(U*V))*(B^2*(H*U))*(B^2*H)*(B*(H/V)) := by simp only [fullCost]; gcongr
    _ = 2*B^5 * sliceCost H U V W .linear := by simp only [sliceCost];ring
    _ ≤ _ := by
      have h : 2 ≤ B^3 := (by linarith : 2 ≤ B).trans (le_self_pow₀ hb (by decide))
      have h' : 2*B^5 ≤ B^8 := by
        rw [show 8 = 3+5 by decide,pow_add]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      exact mul_le_mul_of_nonneg_right h' (by simp only [sliceCost]; positivity)

private theorem swap_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) (h₂ : H ≤ V*W) :
    fullCost H U V W .swapMixed ≤ B^8 * sliceCost H U V W .swapMixed := by
  have hb : 1 ≤ B := by linarith
  have hE : H+V*W ≤ 2*(V*W) := by linarith only [h₂]
  have hw' : U*V*W ≤ B*(H*W) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ W by positivity)]
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*W) := by
    rw [mul_add]
    apply inflated3 hB (by positivity) _ hw'
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U by positivity),hw']
  calc
    _ ≤ U*(B^2*(H*W))*V*(2*(V*W))*W*U := by simp only [fullCost]; gcongr
    _ = 2*B^2 * sliceCost H U V W .swapMixed := by simp only [sliceCost];ring
    _ ≤ _ := by
      have h : 2 ≤ B^6 := (by linarith : 2 ≤ B).trans (le_self_pow₀ hb (by decide))
      have h' : 2*B^2 ≤ B^8 := by
        rw [show 8 = 6+2 by decide,pow_add]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      exact mul_le_mul_of_nonneg_right h' (by simp only [sliceCost]; positivity)

theorem full_le (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hL : 1 ≤ L) (ha : L ≤ A) (hz : L ≤ Z) (ha' : A ≤ B) (_hz' : Z ≤ B)
    {r : Regime} (hr : Allowed L A Z T H U V W t r) :
    fullCost H U V W r ≤ B^8 * sliceCost H U V W r := by
  have h1 := (le_mul_of_one_le_left (show 0 ≤ H by positivity) hL)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ H by positivity)
  have h3 := mul_le_mul_of_nonneg_right hz (show 0 ≤ H by positivity)
  have h4 := mul_le_mul_of_nonneg_right ha' (show 0 ≤ H by positivity)
  have h6 := h2.trans h4
  cases r <;> simp only [Allowed] at hr
  · exact mixed_full hB hh hu hv hw (hr.1.trans h4)
  · exact linear_full hB hh hu hv hw (h1.trans (h2.trans hr.1)) (hr.2.le.trans h6)
  · exact chain_full hB hh hu hv hw (h1.trans hr.1) (h1.trans hr.2)
  · exact swap_full hB hh hu hv hw (hr.2.1.le.trans h6) (h1.trans (h3.trans hr.1))
  · exact swap_full hB hh hu hv hw (hr.2.1.le.trans h6) (h1.trans (h3.trans hr.1))

#print axioms inflated
#print axioms inflated3
#print axioms mixed_full
#print axioms linear_full
#print axioms chain_full
#print axioms swap_full
#print axioms full_le

end PaperII.YChart

