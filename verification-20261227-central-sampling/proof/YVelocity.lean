import YSpec
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart


theorem model_speed (m : Model) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) (j : Fin 6) :
    |originalUpperBodyVelocity (path (field m) t) (field m) j| ≤ 162 := by
  have h := constant_flow (field m)
  have low (i : Fin 6) (hi : i = 0 ∨ i = 3) : |path (field m) t i| ≤ 8 := by
    refine (h.bound i (R:=2) (by norm_num) ?_ t ht).trans_eq (by norm_num)
    intro u _
    rcases hi with rfl|rfl
    · exact field_le m 0
    · exact field_le m 3
  have a := low 0 (Or.inl rfl)
  have d := low 3 (Or.inr rfl)
  have b : |path (field m) t 1| ≤ 72 := by
    refine (h.bound 1 (R:=18) (by norm_num) ?_ t ht).trans_eq (by norm_num)
    intro u hu
    have a' := h.bound 0 (R:=2) (by norm_num) (fun _ _ => field_le m 0) u hu
    change |field m 1+path (field m) u 0*field m 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 1) (mul_le_mul a' (field_le m 3)
      (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
  have v (i : Fin 6) : |field m i| ≤ 162 := (field_le m i).trans (by norm_num)
  fin_cases j
  · exact v 0
  · change |field m 1+path (field m) t 0*field m 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 1) (mul_le_mul a (field_le m 3)
      (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · change |field m 2+path (field m) t 0*field m 4+path (field m) t 1*field m 5| ≤ _
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (add_le_add (field_le m 2) (mul_le_mul a (field_le m 4)
      (abs_nonneg _) (by norm_num))) (mul_le_mul b (field_le m 5)
        (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
  · exact v 3
  · change |field m 4+path (field m) t 3*field m 5| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 4) (mul_le_mul d (field_le m 5)
      (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · exact v 5

theorem model_deviation (m : Model) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 4)
    (hu : u ∈ Icc (0:ℝ) 4) (j : Fin 6) :
    |path (field m) t j-path (field m) u j| ≤ 162*|t-u| := by
  have hd : ∀ x ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt (fun y => path (field m) y j)
        (originalUpperBodyVelocity (path (field m) x) (field m) j) (Icc (0:ℝ) 4) x :=
    fun x hx => hasDerivWithinAt_pi.mp ((constant_flow (field m)).2 x hx) j
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C:=162)
    (fun x hx => by rw [Real.norm_eq_abs]; exact model_speed m x hx j)
    (convex_Icc _ _) hu ht
  simpa only [Real.norm_eq_abs] using h

#print axioms model_speed
#print axioms model_deviation
end PaperII.YChart
