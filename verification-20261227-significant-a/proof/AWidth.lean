import APrimitive
import AMesh
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

theorem physical_box {g : ℝ → Gp} {a H U W B : ℝ} {d e f : ℝ → ℝ}
    (hz : g 0 = 0) (hg : System g a d e f) (hB : 8 ≤ B) (hH : 1 ≤ H)
    (hu : 1 ≤ U) (hw : 1 ≤ W) (ha : |a| ≤ H)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ 4*U ∧ |e t| ≤ 2*B*H ∧ |f t| ≤ 4*W)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    Box H U W (B^6) (a*t) (g t) := by
  have h := zero_lt_one.trans_le hH
  have u := zero_lt_one.trans_le hu
  have w := zero_lt_one.trans_le hw
  let M := max H (U*W)
  have hm : H ≤ M := le_max_left _ _
  have hM := h.trans_le hm
  have hp : U*W ≤ M := le_max_right _ _
  have hA := rate_bound_zero hz hg 0 h.le (fun _ _ => ha)
  have hd := rate_bound_zero hz hg 3 (R:=4*U) (by positivity) (fun s hs => (hb s hs).1)
  have hf := rate_bound_zero hz hg 5 (R:=4*W) (by positivity) (fun s hs => (hb s hs).2.2)
  have hD := rate_bound_zero hz hg 1 (R:=4*H*(4*U)) (by positivity) (by
    intro s hs
    change |g s 0*d s| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hA s hs) (hb s hs).1 (abs_nonneg _) (by positivity))
  have hC := rate_bound_zero hz hg 2 (R:=4*H*(2*B*H)+4*(4*H*(4*U))*(4*W))
    (by positivity) (by
      intro s hs
      change |g s 0*e s+g s 1*f s| ≤ _
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hA s hs) (hb s hs).2.1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hD s hs) (hb s hs).2.2 (abs_nonneg _) (by positivity)))
  have hE := rate_bound_zero hz hg 4 (R:=2*B*H+4*(4*U)*(4*W)) (by positivity) (by
    intro s hs
    change |e s + g s 3*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb s hs).2.1
      (mul_le_mul (hd s hs) (hb s hs).2.2 (abs_nonneg _) (by positivity)))
  have h6 : 32*B+1024 ≤ B^6 := by
    have h5 : (8:ℝ)^5 ≤ B^5 := by gcongr
    rw [pow_succ]
    nlinarith only [hB,mul_le_mul_of_nonneg_right h5 (show 0 ≤ B by linarith)]
  have b6 : 64 ≤ B^6 := by linarith only [h6,hB]
  refine ⟨(hA t ht).trans ?_,(hD t ht).trans ?_,(hC t ht).trans ?_,
    (hd t ht).trans ?_,(hE t ht).trans ?_,(hf t ht).trans ?_,exact_a hz hg t ht⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [b6]) h.le
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right b6 (mul_nonneg h.le u.le))
  · change _ ≤ B^6*(H*M)
    apply le_trans _ (mul_le_mul_of_nonneg_right h6 (mul_nonneg h.le hM.le))
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ H*B by positivity),
      mul_le_mul_of_nonneg_left hp h.le]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [b6]) u.le
  · change _ ≤ B^6*M
    have h' : 8*B+256 ≤ B^6 := by linarith only [h6,hB]
    apply le_trans _ (mul_le_mul_of_nonneg_right h' hM.le)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ B by linarith),hp]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [b6]) w.le

#print axioms physical_box
end PaperII.AChart

