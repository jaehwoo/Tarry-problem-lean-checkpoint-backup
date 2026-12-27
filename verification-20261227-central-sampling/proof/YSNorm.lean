import YSModel
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

variable {p q u d f y a t ε : ℝ}
theorem component (x : Row) (i : Fin 4) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

theorem pairs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem matrix_bound (x : Row) (ha : a = 0 ∨ a = 1) (ht : |t| ≤ 4) :
    ‖model a t x‖ ≤ 64*‖x‖ := by
  have ha₁ : |a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have ha₂ : |1-a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have hs : |t^2/2| ≤ 8 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by norm_num)).trans
      (by norm_num)
  have hc : |t^3/6| ≤ 11 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by norm_num)).trans
      (by norm_num)
  have hk : |t^3/6*a+t*(1-a)| ≤ 15 :=
    (abs_add_le _ _).trans ((add_le_add (pairs hc ha₁) (pairs ht ha₂)).trans (by norm_num))
  have hm {u v A B : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) : |u+v| ≤ A+B :=
    (abs_add_le _ _).trans (add_le_add hu hv)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hh := norm_nonneg x
  fin_cases i
  · exact (component x 0).trans (by linarith)
  · exact (hm (component x 1) (pairs (pairs ht ha₁) (component x 0))).trans (by linarith)
  · exact (hm (hm (component x 2) (pairs ht (component x 1)))
      (pairs (pairs hs ha₁) (component x 0))).trans (by linarith)
  · exact (hm (hm (hm (component x 3) (pairs ht (component x 2)))
      (pairs hs (component x 1))) (pairs hk (component x 0))).trans (by linarith)

def Errors (ε p q u d f y : ℝ) : Prop :=
  |p| ≤ ε ∧ |q| ≤ ε ∧ |u| ≤ ε ∧ |d| ≤ ε ∧ |f| ≤ ε ∧ |y| ≤ ε

theorem field_bound (x : Row) (h : Errors ε p q u d f y) :
    ‖field p q u d f y x‖ ≤ 2*ε*‖x‖ := by
  obtain ⟨hp,hq,hu,hd,hf,hy⟩ := h
  have hε := (abs_nonneg _).trans hp
  have sum {a b : ℝ} (i j : Fin 4) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
      |a*x i+b*x j| ≤ 2*ε*‖x‖ :=
    (abs_add_le _ _).trans ((add_le_add (pairs ha (component x i))
      (pairs hb (component x j))).trans_eq (by ring))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact sum 0 1 (by rw [abs_neg];exact hp : |-p| ≤ ε) hu
  · exact sum 0 1 hq hp
  · exact (pairs hd (component x 1)).trans (by nlinarith [mul_nonneg hε (norm_nonneg x)])
  · exact sum 0 2 hy hf

#print axioms component
#print axioms pairs
#print axioms matrix_bound
#print axioms field_bound
end PaperII.YChart.Swap

