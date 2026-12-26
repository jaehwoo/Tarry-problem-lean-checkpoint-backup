import LocalControl
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
noncomputable section
namespace PaperII.Regular
open Finset Matrix

def Detects {n : ℕ} {ι : Type} (A : Matrix ι (Fin n) ℝ) (b : ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (j : Fin n), ∃ i, b * |x j| ≤ |(A *ᵥ x) i|

theorem detects_tail {n : ℕ} {ι : Type} (A : Matrix ι (Fin (n+1)) ℝ)
    {b : ℝ} (h : Detects A b) : Detects (A.submatrix id Fin.succ) b := by
  intro x j
  obtain ⟨i,hi⟩ := h (Fin.cons 0 x) j.succ
  refine ⟨i,?_⟩
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using hi

def cofactors {n : ℕ} {ι : Type} (A : Matrix ι (Fin (n+1)) ℝ) (r : Fin n → ι) :
    Fin (n+1) → ℝ := fun j => (-1)^(j : ℕ) * (A.submatrix r j.succAbove).det

theorem cofactor_test {n : ℕ} {ι : Type} (A : Matrix ι (Fin (n+1)) ℝ)
    (r : Fin n → ι) (i : ι) :
    (A.submatrix (Fin.cons i r) id).det = (A *ᵥ cofactors A r) i := by
  rw [Matrix.det_succ_row_zero]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  have he : (A.submatrix (Fin.cons i r) id).submatrix Fin.succ j.succAbove =
      A.submatrix r j.succAbove := by
    ext k l
    simp
  rw [he]
  simp only [cofactors, Matrix.submatrix_apply, Fin.cons_zero, id_eq]
  ring

theorem detect_minor {n : ℕ} {ι : Type} (A : Matrix ι (Fin n) ℝ)
    {b : ℝ} (hb : 0 < b) (h : Detects A b) :
    ∃ r : Fin n → ι, b^n ≤ |(A.submatrix r id).det| := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih _ (detects_tail A h)
    obtain ⟨i,hi⟩ := h (cofactors A r) 0
    refine ⟨Fin.cons i r,?_⟩
    rw [cofactor_test,pow_succ']
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) hi
    simp only [cofactors,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
    exact hr

theorem select_minor {n : ℕ} {ι : Type} (A : Matrix ι (Fin n) ℝ)
    {b : ℝ} (hb : 0 < b) (h : Detects A b) :
    ∃ r : Fin n ↪ ι, b^n ≤ |(A.submatrix r id).det| := by
  obtain ⟨r,hr⟩ := detect_minor A hb h
  suffices g : Function.Injective r from ⟨⟨r,g⟩,hr⟩
  intro i j hij
  by_contra hne
  have same : (A.submatrix r id) i = (A.submatrix r id) j := by
    funext k
    simp only [Matrix.submatrix_apply,hij]
  rw [Matrix.det_zero_of_row_eq hne same,abs_zero] at hr
  exact not_le_of_gt (pow_pos hb n) hr

theorem six_coordinate_minor (A : Matrix Out (Fin 6) ℝ)
    {σ : ℝ} (hs : 0 < σ)
    (h : ∀ x : Fin 6 → ℝ, σ * ‖tensor x‖ ≤ ‖tensor (A *ᵥ x)‖) :
    ∃ rows : Fin 6 ↪ Out, (σ/51)^6 ≤ |(A.submatrix rows id).det| := by
  apply select_minor A (by positivity)
  intro x j
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => |(A *ᵥ x) i|) univ_nonempty
  have hv : ‖tensor (A *ᵥ x)‖ ≤ 51 * |(A *ᵥ x) i| := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _ : Out, |(A *ᵥ x) i|^2 := by
        apply sum_le_sum
        intro r hr
        rw [Real.norm_eq_abs,tensor_get]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi r hr) _
      _ ≤ (51 * |(A *ᵥ x) i|)^2 := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        norm_num [Out,I]
        rw [mul_pow,sq_abs]
        nlinarith [sq_nonneg ((A *ᵥ x) i)]
  have hu : |x j| ≤ ‖tensor x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (tensor x) j
  have h₁ := (mul_le_mul_of_nonneg_left hu hs.le).trans ((h x).trans hv)
  exact ⟨i,by linarith⟩

#print axioms six_coordinate_minor
