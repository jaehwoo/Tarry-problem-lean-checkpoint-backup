import PaperILean.SingularValueEuclideanBounds
import Mathlib.Tactic

/-!
Quantitative minor selection for the raw fourteen ordered derivative rows.
This proves the coordinate-minor consequence of Cauchy–Binet directly by
successive cofactor tests. It needs no uniform upper bound on entries.
-/
noncomputable section
open Matrix Finset
namespace PaperI.PlanarPacket

private theorem row_witness {n : ℕ} (A : Matrix (Fin 14) (Fin (n+1)) ℝ)
    {c : ℝ} (hc : 0 < c) (h : c ≤ descendingSingularValues A (Fin.last n))
    (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    ∃ i, (c/14)*|x j| ≤ |(A *ᵥ x) i| := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => |(A *ᵥ x) i|) univ_nonempty
  let u := (WithLp.equiv 2 (Fin (n+1) → ℝ)).symm x
  let v := A.toEuclideanLin u
  have hv (r : Fin 14) : v r = (A *ᵥ x) r := by
    simp only [v,u,Matrix.toEuclideanLin_apply,Equiv.apply_symm_apply]
    rfl
  have hmax : ‖v‖ ≤ 14 * |(A *ᵥ x) i| := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      ∑ r, ‖v r‖^2 ≤ ∑ _ : Fin 14, |(A *ᵥ x) i|^2 := by
        apply sum_le_sum
        intro r hr
        rw [Real.norm_eq_abs,hv]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi r hr) _
      _ ≤ (14*|(A *ᵥ x) i|)^2 := by
        rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg ((A *ᵥ x) i)]
  have hu : |x j| ≤ ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le u j
  have hs : c * |x j| ≤ 14 * |(A *ᵥ x) i| :=
    (mul_le_mul_of_nonneg_left hu hc.le).trans
      (((le_least_descendingSingularValue_iff A c).mp h u).trans hmax)
  exact ⟨i,by linarith⟩

private theorem rows_embedding {n : ℕ} (A : Matrix (Fin 14) (Fin n) ℝ)
    (r : Fin n → Fin 14) {b : ℝ} (hb : 0 < b)
    (h : b ≤ |(A.submatrix r id).det|) :
    ∃ rows : Fin n ↪ Fin 14, b ≤ |(A.submatrix rows id).det| := by
  suffices hr : Function.Injective r from ⟨⟨r,hr⟩,h⟩
  intro i j e
  by_contra ne
  have eq : (A.submatrix r id) i = (A.submatrix r id) j := by
    funext k
    simp only [Matrix.submatrix_apply,e]
  rw [Matrix.det_zero_of_row_eq ne eq,abs_zero] at h
  exact not_le_of_gt hb h

theorem minor_two (A : Matrix (Fin 14) (Fin 2) ℝ)
    {c : ℝ} (hc : 0 < c) (h : c ≤ descendingSingularValues A 1) :
    ∃ rows : Fin 2 ↪ Fin 14, (c/14)^2 ≤ |(A.submatrix rows id).det| := by
  obtain ⟨i,hi⟩ := row_witness A hc h ![1,0] 0
  obtain ⟨j,hj⟩ := row_witness A hc h ![-A i 1,A i 0] 1
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hi hj
  apply rows_embedding A ![i,j] (by positivity)
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero,Matrix.cons_val_one]
  have he : A i 0 * A j 1 - A i 1 * A j 0 = -(A j 0 * A i 1) + A j 1 * A i 0 := by ring
  rw [he]
  apply le_trans _ hj
  rw [sq]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem minor_three (A : Matrix (Fin 14) (Fin 3) ℝ)
    {c : ℝ} (hc : 0 < c) (h : c ≤ descendingSingularValues A 2) :
    ∃ rows : Fin 3 ↪ Fin 14, (c/14)^3 ≤ |(A.submatrix rows id).det| := by
  obtain ⟨i,hi⟩ := row_witness A hc h ![1,0,0] 0
  obtain ⟨j,hj⟩ := row_witness A hc h ![-A i 1,A i 0,0] 1
  obtain ⟨k,hk⟩ := row_witness A hc h ![A i 1*A j 2-A i 2*A j 1,
      A i 2*A j 0-A i 0*A j 2,A i 0*A j 1-A i 1*A j 0] 2
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three] at hi hj hk
  have hmid : (c/14)^2 ≤ |A i 0*A j 1-A i 1*A j 0| := by
    rw [show A i 0*A j 1-A i 1*A j 0=-(A j 0 * A i 1) + A j 1 * A i 0 by ring]
    apply le_trans _ hj
    rw [sq]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  apply rows_embedding A ![i,j,k] (by positivity)
  refine le_trans (b := (c/14)*|A i 0*A j 1-A i 1*A j 0|) ?_ (le_trans hk ?_)
  · rw [show (c/14)^3=(c/14)*(c/14)^2 by ring]
    exact mul_le_mul_of_nonneg_left hmid (by positivity)
  · apply le_of_eq
    congr 1
    simp [Matrix.det_fin_three,Matrix.submatrix_apply]
    ring

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.minor_two
#print axioms PaperI.PlanarPacket.minor_three
