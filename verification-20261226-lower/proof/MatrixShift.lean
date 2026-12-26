import PhysicalFrame
noncomputable section
namespace PaperII.Regular
open PaperI Matrix

theorem triangle_entry (E : Sides) (Q : rotationGroup3) {s : ℝ}
    (hQ : Q ∈ rotationNeighborhood (diag E) s)
    (i j : I) (hij : E.e i ≤ E.e j) :
    |(rotationMatrix Q - 1) i j| < s := by
  let R := rotationMatrix Q - 1
  have h := (matrix_entry_abs_le_opNorm (frameConjugate (diag E) R) i j).trans_lt hQ
  rw [diag, ← diagonalFrameConjugate_eq_frameConjugate,
    diagonalFrameConjugate_abs_apply E.e E.pos] at h
  exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _)
    ((one_le_div (E.pos i)).mpr hij)) h

theorem rotation_entry (E : Sides) (Q : rotationGroup3) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1/10) (hQ : Q ∈ rotationNeighborhood (diag E) s)
    (i j : I) : |(rotationMatrix Q - 1) i j| ≤ 2*s := by
  rcases le_total (E.e i) (E.e j) with hij | hji
  · exact (triangle_entry E Q hQ i j hij).le.trans (by linarith)
  · have hin := rotationNeighborhood_inv_mem (diag E) s (by linarith) Q hQ
    have h := triangle_entry E _ hin j i hji
    rw [rotationMatrix_inv, ← Matrix.transpose_one (n := I) (α := ℝ),
      ← Matrix.transpose_sub, Matrix.transpose_apply] at h
    exact h.le.trans ((div_le_iff₀ (by linarith : 0 < 1-s)).mpr (by nlinarith))

theorem matrix_shift (E : Sides) (p q : Pose) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1/10) (hq : q ∈ window E p s)
    (i j : I) : |(rotationMatrix q.2 - rotationMatrix p.2) i j| ≤ 18*s := by
  let Q := p.2⁻¹ * q.2
  have hm : Q ∈ rotationNeighborhood (diag E) s := by
    obtain ⟨R,hR,e⟩ := hq.2
    unfold Q
    rwa [← e,inv_mul_cancel_left]
  have he : rotationMatrix q.2 - rotationMatrix p.2 =
      rotationMatrix p.2 * (rotationMatrix Q - 1) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← rotationMatrix_mul]
    simp [Q]
  rw [he, Matrix.mul_apply, ← Real.norm_eq_abs]
  refine (dot_norm (fun k => rotationMatrix p.2 i k)
    (fun k => (rotationMatrix Q - 1) k j) 3 (2*s) ?_ ?_).trans_eq (by ring)
  · intro k
    rw [Real.norm_eq_abs]
    exact (matrix_entry_abs_le_opNorm _ i k).trans (rotationMatrix_norm_le_three _)
  · intro k
    rw [Real.norm_eq_abs]
    exact rotation_entry E Q hs hs' hm k j
#print axioms matrix_shift
