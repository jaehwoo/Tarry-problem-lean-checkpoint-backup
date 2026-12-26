import Taylor
noncomputable section
namespace PaperII.Regular
open Finset

/-- Composition in the coordinates (translation, linear part minus I). -/
def combine (x y : Shift) : Shift :=
  (fun i => x.1 i + y.1 i + ∑ k, x.2 i k * y.1 k,
   fun i j => x.2 i j + y.2 i j + ∑ k, x.2 i k * y.2 k j)

theorem dot_norm (x y : Vec) (s t : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ s) (hy : ∀ i, ‖y i‖ ≤ t) :
    ‖∑ k, x k * y k‖ ≤ 3*s*t := by
  calc
    _ ≤ ∑ k, ‖x k * y k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, s*t := sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (hx i) (hy i) (norm_nonneg _) ((norm_nonneg _).trans (hx i))
    _ = _ := by simp [I]; ring

theorem trans_le (x : Shift) (i : I) : ‖x.1 i‖ ≤ ‖x‖ :=
  (norm_le_pi_norm x.1 i).trans (le_max_left _ _)
theorem entry_le (x : Shift) (i j : I) : ‖x.2 i j‖ ≤ ‖x‖ :=
  ((norm_le_pi_norm (x.2 i) j).trans (norm_le_pi_norm x.2 i)).trans (le_max_right _ _)

theorem cross_error (x y : Shift) : ‖combine x y - (x+y)‖ ≤ 3*‖x‖*‖y‖ := by
  have h : 0 ≤ 3*‖x‖*‖y‖ := by positivity
  apply max_le
  · refine (pi_norm_le_iff_of_nonneg h).mpr fun i => ?_
    simp only [combine, Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left]
    exact dot_norm (x.2 i) y.1 _ _ (entry_le x i) (trans_le y)
  · refine (pi_norm_le_iff_of_nonneg h).mpr fun i =>
      (pi_norm_le_iff_of_nonneg h).mpr fun j => ?_
    simp only [combine, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left]
    exact dot_norm (x.2 i) (fun k => y.2 k j) _ _ (entry_le x i) (fun k => entry_le y k j)

theorem product_le (x y : Shift) : ‖combine x y‖ ≤ ‖x‖ + ‖y‖ + 3*‖x‖*‖y‖ := by
  have h : ‖combine x y‖ ≤ ‖combine x y - (x+y)‖ + ‖x+y‖ := by
    simpa using norm_add_le (combine x y - (x+y)) (x+y)
  linarith [cross_error x y, norm_add_le x y]

theorem product_containment (x y : Shift) (s : ℝ)
    (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (hs : s ≤ 1) : ‖combine x y‖ ≤ 5*s := by
  have h : ‖x‖ * ‖y‖ ≤ s := (mul_le_of_le_one_right (norm_nonneg x) (hy.trans hs)).trans hx
  linarith [product_le x y]

theorem inverse_containment (x y : Shift) (s : ℝ) (hx : ‖x‖ ≤ s)
    (hs : s ≤ 1/6) (he : combine x y = 0) : ‖y‖ ≤ 2*s := by
  have h := cross_error x y
  rw [he, zero_sub, norm_neg] at h
  have hh : ‖y‖ ≤ ‖x+y‖ + ‖x‖ := by simpa using norm_sub_le (x+y) x
  nlinarith [mul_le_mul_of_nonneg_right (hx.trans hs) (norm_nonneg y)]
