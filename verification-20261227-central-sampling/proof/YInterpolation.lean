import YSpec
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

variable {ε : ℝ}

theorem near_crossing {p v : ℝ → ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
    (h0 : p 0 = 0) (hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt p (v t) (Icc (0:ℝ) 4) t)
    (h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-a| ≤ ε/4096 ∧ p t = a := by
  have dx : ∀ u ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt (fun x => p x-x) (v u-1) (Icc (0:ℝ) 4) u :=
    fun u hu => (hd u hu).sub (hasDerivAt_id' u).hasDerivWithinAt
  have hb : ∀ u ∈ Ico (0:ℝ) 4, ‖v u-1‖ ≤ ε/16384 :=
    fun u hu => by rw [Real.norm_eq_abs]; exact h u ⟨hu.1,hu.2.le⟩
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : |p t-t| ≤ ε/4096 := by
    have he := norm_image_sub_le_of_norm_deriv_le_segment' dx hb t ht
    rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,sub_zero] at he
    linarith only [he,mul_le_mul_of_nonneg_left ht.2 hε.le]
  have ht := (abs_le.mp (hx 4 (by constructor <;> norm_num))).1
  have ha' : a ∈ Icc (p 0) (p 4) := by
    rw [h0]
    exact ⟨ha.1,by linarith only [ha.2,h1,ht]⟩
  obtain ⟨t,hi,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4)
    (f:=p) (fun x h' => (hd x h').continuousWithinAt) ha'
  exact ⟨t,hi,by rw [abs_sub_comm,← he];exact hx t hi,he⟩

theorem node_three (m : Model) (j : Fin m.m) : (j.val:ℝ) ∈ Icc (0:ℝ) 3 := by
  have h : m.m ≤ 4 := by cases m <;> decide
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show j.val ≤ 3 by omega)⟩

#print axioms near_crossing
#print axioms node_three
end PaperII.YChart
