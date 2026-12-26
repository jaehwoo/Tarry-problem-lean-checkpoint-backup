import PhysicalFrame
noncomputable section
namespace PaperII.Regular
open PaperI Finset

theorem norm_to_phys (v : Vec) (s : ℝ) (hs : 0 < s) (h : ‖v‖ ≤ s) :
    physicalEuclideanNorm v < 4*s := by
  have he : (∑ i, v i ^ 2) ≤ ∑ _ : I, s ^ 2 := by
    apply sum_le_sum
    intro i _
    have hv := (norm_le_pi_norm v i).trans h
    rw [Real.norm_eq_abs] at hv
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  simp only [sum_const, card_univ, I, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at he
  exact (Real.sqrt_lt (by positivity) (by positivity)).mpr (by nlinarith [sq_pos_of_pos hs])

theorem relative_in_window (E : Sides) (p q : Pose) {s : ℝ}
    (hs : 0 < s) (hr : ‖rel (frame E p) (frame E q)‖ ≤ s) :
    q ∈ window E p (4*s) := by
  rw [relative_formula] at hr
  have h := (max_le_iff.mp (show max
    ‖(physical E p).val⁻¹.mulVec (q.1-p.1)‖
    ‖(fun i j => ((physical E p).val⁻¹ * (physical E q).val - 1) i j)‖ ≤ s from hr))
  constructor
  · exact mem_frameBall_of_normalized_displacement (physical E p) q.1 p.1 (4*s)
      (by positivity) (norm_to_phys _ _ hs h.1)
  · refine ⟨p.2⁻¹ * q.2, ?_, mul_inv_cancel_left _ _⟩
    rw [mem_rotationNeighborhood_iff, ← rotatedPositiveFrame_relative]
    refine lt_of_le_of_lt (matrix_opNorm_le_three_mul_entry_bound _ s hs.le ?_) (by linarith)
    intro i j
    have hq := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h.2)
    rw [Real.norm_eq_abs] at hq
    exact hq

theorem window_comp (E : Sides) (p q r : Pose) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1/10) (hq : q ∈ window E p s) (hr : r ∈ window E q s) :
    r ∈ window E p (20*s) := by
  have h : ‖rel (frame E p) (frame E r)‖ ≤ 5*s :=
    step_forward (by linarith : s ≤ 1)
      (show frame E q ∈ neighborhood (frame E p) s from in_window_relative E p q hs hq)
      (in_window_relative E q r hs hr)
  rw [show 20*s = 4*(5*s) by ring]
  exact relative_in_window E p r (by positivity) h

theorem window_inv (E : Sides) (p q : Pose) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1/10) (hq : q ∈ window E p s) :
    p ∈ window E q (8*s) := by
  have h : ‖rel (frame E q) (frame E p)‖ ≤ 2*s :=
    step_back (by linarith : s ≤ 1/6)
      (show frame E q ∈ neighborhood (frame E p) s from in_window_relative E p q hs hq)
  rw [show 8*s = 4*(2*s) by ring]
  exact relative_in_window E q p (by positivity) h
