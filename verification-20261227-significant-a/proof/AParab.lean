import APrimitive
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

variable {g : ℝ → Gp} {d e f : ℝ → ℝ} {δ : ℝ}

theorem parab_flow (hδ : 0 < δ) (hz : g 0 = 0) (hg : System g 2 d e f)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ 2*δ ∧ |e t-1| ≤ δ ∧ |f t| ≤ 2)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = 2*t ∧ |g t 1| ≤ 64*δ ∧ |g t 2-t^2| ≤ 544*δ ∧
    |g t 3| ≤ 8*δ ∧ |g t 4-t| ≤ 68*δ ∧ |g t 5| ≤ 8 := by
  have ha := exact_a hz hg
  have hA (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : |g u 0| ≤ 8 := by
    rw [ha u hu,abs_of_nonneg (by exact mul_nonneg (by norm_num) hu.1)]
    linarith only [hu.2]
  have hd := rate_bound_zero hz hg 3 (R:=2*δ) (by positivity) (fun u hu => (hb u hu).1)
  have hf := rate_bound_zero hz hg 5 (R:=2) (by norm_num) (fun u hu => (hb u hu).2.2)
  have hB := rate_bound_zero hz hg 1 (R:=8*(2*δ)) (by positivity) (by
    intro u hu
    change |g u 0*d u| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hA u hu) (hb u hu).1 (abs_nonneg _) (by norm_num))
  have hE := rate_bound_one hz hg 4 (R:=δ + 4*(2*δ)*2) (by positivity) (by
    intro u hu
    change |e u + g u 3*f u - 1| ≤ _
    rw [add_sub_right_comm]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb u hu).2.1
      (mul_le_mul (hd u hu) (hb u hu).2.2 (abs_nonneg _) (by positivity)))
  have hC := primitive_bound hz hg 2 (p:=fun u => u^2) (q:=fun u => 2*u)
    (by norm_num) (fun u => by convert (hasDerivAt_id' u).pow 2 using 1; norm_num)
    (R:=8*δ + (4*(8*(2*δ)))*2) (by positivity) (by
      intro u hu
      change |g u 0*e u + g u 1*f u - 2*u| ≤ _
      rw [← ha u hu,add_sub_right_comm,← mul_sub_one]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hA u hu) (hb u hu).2.1 (abs_nonneg _) (by norm_num))
        (mul_le_mul (hB u hu) (hb u hu).2.2 (abs_nonneg _) (by positivity)))
  exact ⟨ha t ht,(hB t ht).trans_eq (by ring),(hC t ht).trans_eq (by ring),
    (hd t ht).trans_eq (by ring),(hE t ht).trans_eq (by ring),(hf t ht).trans_eq (by norm_num)⟩
#print axioms parab_flow
end PaperII.AChart

