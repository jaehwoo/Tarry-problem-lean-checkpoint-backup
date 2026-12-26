import Neighborhood
import Haar
import Mathlib.Tactic.Abel
noncomputable section
namespace PaperII.Regular
open PaperI

abbrev Matrix3 := Matrix I I ℝ

def parameters (c : Vec) (B : Matrix3) : Shift := (c, fun i j => (B-1) i j)
theorem params_act (c v : Vec) (B : Matrix3) : act (parameters c B) v = c + B.mulVec v := by
  have he : ∀ i j, mat (parameters c B) i j = B i j := by
    intro i j
    simp [mat, parameters, Matrix.one_apply]
  funext i
  change c i + (∑ j, mat (parameters c B) i j * v j) = c i + (∑ j, B i j * v j)
  simp only [he]

def frameOf (c : Vec) (B : PositiveFrame) : Frame where
  fw := parameters c B.val
  bw := parameters (-(B.val⁻¹.mulVec c)) B.val⁻¹
  left := by
    intro v
    rw [params_act, params_act, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B.val (isUnit_iff_ne_zero.mpr B.property.ne'), Matrix.one_mulVec]
    abel
  right := by
    intro v
    rw [params_act, params_act, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B.val (isUnit_iff_ne_zero.mpr B.property.ne'),
      Matrix.one_mulVec, Matrix.one_mulVec]
    abel

def frame (E : Sides) (p : Pose) := frameOf p.1 (physical E p)

theorem frame_action (E : Sides) (p : Pose) (v : Vec) :
    act (frame E p).fw v = p.1 + (rotationMatrix p.2 * Matrix.diagonal E.e).mulVec v :=
  params_act _ _ _

theorem relative_formula (E : Sides) (p q : Pose) :
    rel (frame E p) (frame E q) =
      parameters ((physical E p).val⁻¹.mulVec (q.1 - p.1))
        ((physical E p).val⁻¹ * (physical E q).val) := by
  apply act_inj
  intro v
  rw [rel, act_combine]
  change act (parameters _ _) (act (parameters _ _) v) = _
  rw [params_act, params_act, params_act, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

theorem in_window_relative (E : Sides) (p q : Pose) {s : ℝ}
    (hs : 0 < s) (hq : q ∈ window E p s) :
    ‖rel (frame E p) (frame E q)‖ ≤ s := by
  obtain ⟨ht,ho⟩ := hq
  have h₁ := frameBall_normalized_displacement_lt p.1 s hs (physical E p) ht
  have hm : p.2⁻¹ * q.2 ∈ rotationNeighborhood (diag E) s := by
    obtain ⟨R,hR,e⟩ := ho
    rwa [← e,inv_mul_cancel_left]
  have h₂ := rotatedPositiveFrame_relative_error (diag E) p.2 q.2 s hm
  rw [relative_formula]
  apply max_le
  · exact (physical_pi_norm_le _).trans h₁.le
  · refine (pi_norm_le_iff_of_nonneg hs.le).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hs.le).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (matrix_entry_abs_le_opNorm _ i j).trans h₂.le
