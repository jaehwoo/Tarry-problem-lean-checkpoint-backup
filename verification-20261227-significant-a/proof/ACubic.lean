import APrimitive
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

variable {g : ℝ → Gp} {d e f : ℝ → ℝ} {δ : ℝ}

theorem product_error {x y f X Y : ℝ} (hx : |x-y| ≤ X) (hy : |y| ≤ Y)
    (h : |f-1| ≤ δ) (h1 : δ ≤ 1) :
    |x*f-y| ≤ X*2+Y*δ := by
  have hf : |f| ≤ 2 := by linarith only [h,h1,abs_sub_abs_le_abs_sub f 1,abs_one (α:=ℝ)]
  rw [show x*f-y = (x-y)*f + y*(f-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hf (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hy h (abs_nonneg _) ((abs_nonneg _).trans hy))

theorem cubic_flow (hδ : 0 < δ) (h1 : δ ≤ 1) (hz : g 0 = 0) (hg : System g 1 d e f)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t-1| ≤ δ ∧ |e t| ≤ 2*δ ∧ |f t-1| ≤ δ)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = t ∧ |g t 1-t^2/2| ≤ 16*δ ∧ |g t 2-t^3/6| ≤ 192*δ ∧
    |g t 3-t| ≤ 4*δ ∧ |g t 4-t^2/2| ≤ 56*δ ∧ |g t 5-t| ≤ 4*δ := by
  have ha (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : g u 0 = u := by
    simpa only [one_mul] using exact_a hz hg u hu
  have hu4 (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : |u| ≤ 4 := by
    rw [abs_of_nonneg hu.1]; exact hu.2
  have hd := rate_bound_one hz hg 3 hδ.le (fun u hu => (hb u hu).1)
  have hf := rate_bound_one hz hg 5 hδ.le (fun u hu => (hb u hu).2.2)
  have hB := rate_bound_linear hz hg 1 (R:=4*δ) (by positivity) (by
    intro u hu
    change |g u 0*d u-u| ≤ _
    rw [ha u hu,← mul_sub_one,abs_mul]
    exact mul_le_mul (hu4 u hu) (hb u hu).1 (abs_nonneg _) (by norm_num))
  have hE := rate_bound_linear hz hg 4 (R:=2*δ+(4*δ*2+4*δ)) (by positivity) (by
    intro u hu
    change |e u + g u 3*f u-u| ≤ _
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (add_le_add (hb u hu).2.1
      (product_error (hd u hu) (hu4 u hu) (hb u hu).2.2 h1)))
  have hC := rate_bound_quadratic hz hg 2 (R:=4*(2*δ)+(4*(4*δ)*2+8*δ)) (by positivity) (by
    intro u hu
    change |g u 0*e u + g u 1*f u-u^2/2| ≤ _
    rw [ha u hu,add_sub_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h2 : |u^2/2| ≤ 8 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith only [hu.1,hu.2]
    exact add_le_add (mul_le_mul (hu4 u hu) (hb u hu).2.1 (abs_nonneg _) (by norm_num))
      (product_error (hB u hu) h2 (hb u hu).2.2 h1))
  exact ⟨ha t ht,(hB t ht).trans_eq (by ring),(hC t ht).trans_eq (by ring),
    hd t ht,(hE t ht).trans_eq (by ring),hf t ht⟩

#print axioms product_error
#print axioms cubic_flow
end PaperII.AChart

