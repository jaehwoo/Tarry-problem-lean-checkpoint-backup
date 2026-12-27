import YWitness
import YSComparison

/-! Pass from the doubled reference widths in the ordinary remainder
to the prepared suprema in the coordinate-interchange comparison. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

open Actual (width)
open PaperII.DChart (Span)

variable {N B C H L s p R V W u : ℝ}

theorem span_width (hN : 8 ≤ N) (hB : N^100 ≤ B) (hH : 1 ≤ H)
    (hp : |p| ≤ N) (hs : Span N H p s) :
    let U := max 1 s
    width H p ≤ 2*U ∧ U ≤ N*width H p ∧ U ≤ B*H := by
  intro U
  have h : 1 ≤ N := by linarith
  have h0 : 0 ≤ H := by linarith
  have hn : 0 ≤ N := by linarith
  have h2 : N^2 ≤ B := (pow_le_pow_right₀ h (by norm_num : 2 ≤ (100:ℕ))).trans hB
  have hb : 1 ≤ B := (one_le_pow₀ h).trans h2
  have hw := le_max_right (1:ℝ) (H*|p|)
  have hw' := le_max_left (1:ℝ) (H*|p|)
  refine ⟨mul_le_mul_of_nonneg_left (max_le_max le_rfl hs.lo) (by norm_num),
    max_le ?_ ?_,max_le (one_le_mul_of_one_le_of_one_le hb hH) ?_⟩
  · exact h.trans (le_mul_of_one_le_right hn (Actual.width_one H p))
  · exact hs.hi.trans (mul_le_mul_of_nonneg_left (by unfold width; linarith only [hw,hw']) hn)
  · calc
      _ ≤ N*(H*N) := hs.hi.trans (by gcongr)
      _ = N^2*H := by ring
      _ ≤ _ := by gcongr

theorem span_tests {a d g : ℝ}
    (hN : 8 ≤ N) (hB : N^100 ≤ B) (hH : 1 ≤ H) (hL : B^12 ≤ L)
    (ha : |a| ≤ N) (hd : |d| ≤ N) (hg : |g| ≤ N)
    (hR : Span N H a R) (hV : Span N H d V) (hW : Span N H g W)
    (hρ : width H a*width H d < N^20*H) (hσ : L*H ≤ width H d*width H g) :
    let U := max 1 R
    let D := max 1 V
    U ≤ B*H ∧ D ≤ B*H ∧ 1 ≤ W ∧ W ≤ B*H ∧
    U*D/H ≤ B ∧ B^9 ≤ D*W/H := by
  intro U D
  obtain ⟨_,hU,hU'⟩ := span_width hN hB hH ha hR
  obtain ⟨hd',hD,hD'⟩ := span_width hN hB hH hd hV
  obtain ⟨hg',_,hg''⟩ := span_width hN hB hH hg hW
  have hn : 1 ≤ N := by linarith
  have h : 0 < H := by linarith
  have hb : 8 ≤ B := hN.trans ((le_self_pow₀ hn (by norm_num)).trans hB)
  have hb1 : 1 ≤ B := by linarith
  have hB1 : 0 < B := by linarith
  have h2 : N^22 ≤ B := (pow_le_pow_right₀ hn (by norm_num : 22 ≤ (100:ℕ))).trans hB
  have hU0 : 0 ≤ U := zero_le_one.trans (le_max_left _ _)
  have hD0 : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hσ' : B^9*H ≤ D*max 1 W := by
    have h3 : 4 ≤ B^3 := (by linarith : 4 ≤ B).trans (le_self_pow₀ hb1 (by norm_num))
    have h4 : 4*B^9 ≤ L := (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ B^9)).trans
      ((show B^3*B^9 = B^12 by ring).le.trans hL)
    have h5 := (mul_le_mul_of_nonneg_right h4 h.le).trans
      (hσ.trans (mul_le_mul hd' hg' (zero_le_one.trans (Actual.width_one _ _))
        (by positivity : 0 ≤ 2*D)))
    change 4*B^9*H ≤ 2*D*(2*max 1 W) at h5
    linarith only [h5]
  have hw : 1 ≤ W := by
    by_contra! ht
    rw [max_eq_left ht.le,mul_one] at hσ'
    have h9 := le_of_mul_le_mul_right (hσ'.trans hD') h
    have h2' : B^2 ≤ B^9 := pow_le_pow_right₀ hb1 (by norm_num)
    nlinarith only [h2',h9,hb]
  rw [max_eq_right hw] at hg'' hσ'
  refine ⟨hU',hD',hw,hg'',(div_le_iff₀ h).mpr ?_,(le_div_iff₀ h).mpr hσ'⟩
  calc
    _ ≤ N*width H a*(N*width H d) := mul_le_mul hU hD hD0 (hU0.trans hU)
    _ = N^2*(width H a*width H d) := by ring
    _ ≤ N^2*(N^20*H) := by gcongr
    _ = N^22*H := by ring
    _ ≤ _ := by gcongr

theorem size_bound (hB : 256 ≤ B) (hH : 0 < H) (hV : 0 < V)
    (hv : V ≤ B*H) (hρ : R*V/H ≤ B) (hu : u ≤ B*(V/H)*(1+R*V/H)) :
    u ≤ B^4 := by
  have h : 0 < B := by linarith
  have h1 := (div_le_iff₀ hH).mpr hv
  have h2 : 1+B ≤ B^2 := by nlinarith
  calc
    _ ≤ B*(V/H)*(1+R*V/H) := hu
    _ ≤ B*B*B^2 := mul_le_mul_of_nonneg_left
      ((add_le_add (le_refl 1) hρ).trans h2) (by positivity : 0 ≤ B*(V/H)) |>.trans
        (by gcongr)
    _ = _ := by ring

#print axioms span_width
#print axioms span_tests
#print axioms size_bound
end PaperII.YChart.Swap

