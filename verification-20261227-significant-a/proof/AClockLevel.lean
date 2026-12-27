import ACentralFlow

/-! Positive speed in the signed, normalized coordinate implies
unique crossings of the prescribed levels. The endpoint 2 uses only
the half-speed lower bound. -/
noncomputable section
open Set
namespace PaperII.AChart.Triangular

structure LevelClock (p v : ℝ → ℝ) : Prop where
  zero : p 0 = 0
  deriv : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt p (v t) (Icc (0:ℝ) 4) t
  near : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ 1/2

namespace LevelClock
variable {p v : ℝ → ℝ}

theorem speed (h : LevelClock p v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) :
    1/2 ≤ v t ∧ v t ≤ 3/2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.near t ht)
  constructor <;> linarith

theorem strict (h : LevelClock p v) : StrictMonoOn p (Icc (0:ℝ) 4) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun x hx => (h.deriv x hx).continuousWithinAt)
    (fun t ht => (h.deriv t (interior_subset ht)).mono interior_subset)
    (fun _ ht => lt_of_lt_of_le (by norm_num) (h.speed (interior_subset ht)).1)

theorem error (h : LevelClock p v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) :
    |p t-t| ≤ t/2 := by
  have hd : ∀ u ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt (fun x => p x-x) (v u-1) (Icc (0:ℝ) 4) u :=
    fun u hu => (h.deriv u hu).sub (hasDerivAt_id' u).hasDerivWithinAt
  have hb : ∀ u ∈ Ico (0:ℝ) 4, ‖v u-1‖ ≤ 1/2 :=
    fun u hu => by rw [Real.norm_eq_abs]; exact h.near u ⟨hu.1,hu.2.le⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ht
  rw [h.zero,sub_zero,sub_zero,Real.norm_eq_abs,sub_zero] at he
  exact he.trans_eq (by ring)

theorem crossing (h : LevelClock p v) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) :
    ∃! t, t ∈ Icc (0:ℝ) 4 ∧ p t = y := by
  have he := (abs_le.mp (h.error (t:=4) (by constructor <;> norm_num))).1
  have hr : y ∈ Icc (p 0) (p 4) := by
    rw [h.zero]
    exact ⟨hy.1,by linarith only [hy.2,he]⟩
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4)
    (f:=p) (fun x hx => (h.deriv x hx).continuousWithinAt) hr
  exact ⟨t,⟨ht,ht'⟩,fun _ hu => h.strict.injOn hu.1 ht (hu.2.trans ht'.symm)⟩

#print axioms speed
#print axioms strict
#print axioms error
#print axioms crossing
end LevelClock
end PaperII.AChart.Triangular
