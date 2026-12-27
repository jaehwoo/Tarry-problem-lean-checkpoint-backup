import YSOrder

/-! I1649–1653. Account separately for the lower shear and the diagonal.
The scale ratio allows signed axes and conditioning factors. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

variable {B H U V W w θ α D β X Y m : ℝ}

theorem aspect (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (hB : 1 ≤ B) (hm0 : 0 ≤ m) (hm : m ≤ B*(V/H)*(1+U*V/H)) :
    U*localX θ (m*W)/W ≤ B*(U*V/H/(V*W/H)+θ^2*(U*V/H)*(1+U*V/H)) := by
  have h0 : 0 ≤ U*V/H/(V*W/H) := by positivity
  have h1 : U*localX θ (m*W)/W ≤ U*V/H/(V*W/H)+θ^2*U*m := by
    have hh : localX θ (m*W) ≤ 1+θ^2*(m*W) := by
      unfold localX
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by norm_num))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hU) hW.le).trans_eq
      (by field_simp;ring)
  refine h1.trans ?_
  rw [mul_add B]
  apply add_le_add (le_mul_of_one_le_left h0 hB)
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ θ^2*U)).trans_eq (by ring)

theorem nontriangular (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (hB : 1 ≤ B) (ht : 0 < θ) (hw : |w| ≤ θ*H) (ha : H*|α| ≤ U)
    (hd : H*|D| ≤ V) (hb : 1 ≤ B*|β|) (hm0 : 0 ≤ m)
    (hm : m ≤ B*(V/H)*(1+U*V/H))
    (hxy : |X/Y| ≤ B*localX θ (m*W)/(θ*W)) :
    |w*(D/β)*α| + |w*α*X/Y| ≤ B^2*budget (U*V/H) (V*W/H) θ := by
  have hp : 0 < B := by linarith
  have hβ : 0 < |β| := pos_of_mul_pos_right (by linarith : 0 < B*|β|) hp.le
  have had : |α| ≤ U/H := (le_div_iff₀ hH).mpr (by rwa [mul_comm])
  have hdd : |D/β| ≤ B*(V/H) := by
    rw [abs_div,div_eq_mul_one_div]
    calc
      _ ≤ V/H*B := mul_le_mul ((le_div_iff₀ hH).mpr (by rwa [mul_comm]))
        ((div_le_iff₀ hβ).mpr hb) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hdiag : |w*(D/β)*α| ≤ B^2*(θ*(U*V/H)) := by
    calc
      _ ≤ θ*H*(B*(V/H))*(U/H) := pairs (pairs hw hdd) had
      _ = B*(θ*(U*V/H)) := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hshear : |w*α*X/Y| ≤ B^2*(U*V/H/(V*W/H)+θ^2*(U*V/H)*(1+U*V/H)) := by
    rw [mul_div_assoc]
    calc
      _ ≤ θ*H*(U/H)*(B*localX θ (m*W)/(θ*W)) := pairs (pairs hw had) hxy
      _ = B*(U*localX θ (m*W)/W) := by field_simp;ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (aspect hH hU hV hW hB hm0 hm) hp.le).trans_eq (by ring)
  unfold budget
  linarith only [hdiag,hshear]

#print axioms aspect
#print axioms nontriangular
end PaperII.YChart.Swap

