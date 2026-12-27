import DNetBox
import PaperILean.OriginalUpperBodyFlow

/-! I1518–1525 and II841–845. Bound original relative frames on the
rescaled sample interval. The initial frame can be the correction at
the anchor. Terms involving the initial frame are included in every layer. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.DChart

private theorem path_coord {x v : ℝ → Gp}
    (hx : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t)
    (hz : ‖x 0‖ ≤ 1/2) (j : Fin 6) {B : ℝ} (hB : 1 ≤ B)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |originalUpperBodyVelocity (x t) (v t) j| ≤ B) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |x t j| ≤ 5*B := by
  let f := fun t => x t j
  let b := fun t => originalUpperBodyVelocity (x t) (v t) j
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt f (b t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => hasDerivWithinAt_pi.mp (hx t ht) j
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖b t‖ ≤ B :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hi : |f 0| ≤ 1/2 := (norm_le_pi_norm (x 0) j).trans hz
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [Real.norm_eq_abs,sub_zero,mul_comm] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right ht.2 (zero_le_one.trans hB))
  have h'' := abs_add_le (f t - f 0) (f 0)
  rw [sub_add_cancel] at h''
  change |f t| ≤ _
  linarith only [h',h'',hi,hB]

private theorem box_pair {u x w B X Y : ℝ}
    (hu : |u| ≤ B) (hx : |x| ≤ 5*X) (hw : |w| ≤ Y) (hB : B ≤ X*Y) :
    |u + x*w| ≤ 6*(X*Y) := by
  have h : |x*w| ≤ 5*X*Y := by
    rw [abs_mul]
    exact mul_le_mul hx hw (abs_nonneg _) ((abs_nonneg _).trans hx)
  linarith only [abs_add_le u (x*w),hu,h,hB]

theorem path_box {C H U W : ℝ} (x v : ℝ → Gp)
    (hx : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t)
    (hz : ‖x 0‖ ≤ 1/2)
    (hH : 1 ≤ H) (hU : 1 ≤ U) (hW : 1 ≤ W) (hC : 1 ≤ C)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |v t 0| ≤ C*U ∧ |v t 1| ≤ C*H ∧ |v t 2| ≤ C*H ∧
      |v t 3| ≤ C*H ∧ |v t 4| ≤ C*H ∧ |v t 5| ≤ C*W) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, Fits (512*C^3) (DBox H U W) (x t) := by
  have hc := zero_le_one.trans hC
  have hh := zero_le_one.trans hH
  have hu := zero_le_one.trans hU
  have hw := zero_le_one.trans hW
  have ha := one_le_mul_of_one_le_of_one_le hC hU
  have hd := one_le_mul_of_one_le_of_one_le hC hH
  have hf := one_le_mul_of_one_le_of_one_le hC hW
  have a := path_coord hx hz 0 ha (fun t ht => (hr t ht).1)
  have d := path_coord hx hz 3 hd (fun t ht => (hr t ht).2.2.2.1)
  have f := path_coord hx hz 5 hf (fun t ht => (hr t ht).2.2.2.2.2)
  have hb := one_le_mul_of_one_le_of_one_le ha hd
  have he := one_le_mul_of_one_le_of_one_le hd hf
  have hb' := le_mul_of_one_le_left (zero_le_one.trans hd) ha
  have he' := le_mul_of_one_le_right (zero_le_one.trans hd) hf
  have b := path_coord hx hz 1 (B := 6*(C*U*(C*H))) (by linarith only [hb])
    (fun t ht => box_pair (hr t ht).2.1 (a t ht) (hr t ht).2.2.2.1 hb')
  have e := path_coord hx hz 4 (B := 6*(C*H*(C*W))) (by linarith only [he])
    (fun t ht => box_pair (hr t ht).2.2.2.2.1 (d t ht) (hr t ht).2.2.2.2.2 he')
  have hX := one_le_mul_of_one_le_of_one_le hb hf
  have hX' := le_mul_of_one_le_right (zero_le_one.trans hb) hf
  have c := path_coord hx hz 2 (B := 36*(C*U*(C*H)*(C*W))) (by linarith only [hX]) (by
    intro t ht
    have hp : |v t 2 + x t 0 * v t 4| ≤ 6*(C*U*(C*H)) :=
      box_pair (hr t ht).2.2.1 (a t ht) (hr t ht).2.2.2.2.1 hb'
    have hq : |x t 1 * v t 5| ≤ 5*(6*(C*U*(C*H)))*(C*W) := by
      rw [abs_mul]
      exact mul_le_mul (b t ht) (hr t ht).2.2.2.2.2 (abs_nonneg _) (by positivity)
    change |v t 2 + x t 0 * v t 4 + x t 1 * v t 5| ≤ _
    linarith only [hp,hq,hX',abs_add_le (v t 2 + x t 0 * v t 4) (x t 1 * v t 5)])
  have h₁ : C ≤ C^3 := by simpa using pow_le_pow_right₀ hC (by decide : 1 ≤ 3)
  have h₂ : C^2 ≤ C^3 := pow_le_pow_right₀ hC (by decide)
  have h₃ : 0 ≤ C^3 := by positivity
  have h₄ : 5*C ≤ 512*C^3 := by linarith only [h₁,h₃]
  have h₅ : 30*C^2 ≤ 512*C^3 := by linarith only [h₂,h₃]
  have h₆ : 180*C^3 ≤ 512*C^3 := by linarith only [h₃]
  intro t ht i
  fin_cases i
  · exact (a t ht).trans ((le_of_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right h₄ hu))
  · exact (b t ht).trans ((le_of_eq (by ring : 5*(6*(C*U*(C*H))) = 30*C^2*(H*U))).trans
      (mul_le_mul_of_nonneg_right h₅ (by positivity)))
  · exact (c t ht).trans ((le_of_eq (by ring :
        5*(36*(C*U*(C*H)*(C*W))) = 180*C^3*(H*U*W))).trans
      (mul_le_mul_of_nonneg_right h₆ (by positivity)))
  · exact (d t ht).trans ((le_of_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right h₄ hh))
  · exact (e t ht).trans ((le_of_eq (by ring : 5*(6*(C*H*(C*W))) = 30*C^2*(H*W))).trans
      (mul_le_mul_of_nonneg_right h₅ (by positivity)))
  · exact (f t ht).trans ((le_of_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right h₄ hw))

#print axioms path_box

theorem path_box_pow {P H U W : ℝ} {c : ℕ} (x v : ℝ → Gp)
    (hx : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t)
    (hz : ‖x 0‖ ≤ 1/2)
    (hH : 1 ≤ H) (hU : 1 ≤ U) (hW : 1 ≤ W) (hP : 2 ≤ P)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |v t 0| ≤ P^c*U ∧ |v t 1| ≤ P^c*H ∧ |v t 2| ≤ P^c*H ∧
      |v t 3| ≤ P^c*H ∧ |v t 4| ≤ P^c*H ∧ |v t 5| ≤ P^c*W) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, Fits (P^(9+3*c)) (DBox H U W) (x t) := by
  have hC : 1 ≤ P^c := one_le_pow₀ (by linarith)
  have h9 : 512 ≤ P^9 := by
    exact (show (512:ℝ) = 2^9 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hP 9)
  have hE : 512 * (P^c)^3 ≤ P^(9+3*c) := by
    rw [pow_add,Nat.mul_comm 3 c,pow_mul]
    exact mul_le_mul_of_nonneg_right h9 (by positivity)
  intro t ht i
  apply (path_box x v hx hz hH hU hW hC hr t ht i).trans
  apply mul_le_mul_of_nonneg_right hE
  have hh := zero_le_one.trans hH
  have hu := zero_le_one.trans hU
  have hw := zero_le_one.trans hW
  fin_cases i <;> simp [DBox] <;> positivity

#print axioms path_box_pow
end PaperII.DChart
