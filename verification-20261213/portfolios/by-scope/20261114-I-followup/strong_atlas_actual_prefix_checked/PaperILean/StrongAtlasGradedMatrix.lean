import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

noncomputable section

namespace PaperI.StrongAtlas

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Gauge an actual rectangular row/column matrix by a fixed enumeration of its
columns as rows. All transfer equalities below use one unchanged enumeration. -/
def atlasDet (e : ι ≃ κ) (A : Matrix ι κ ℝ) : ℝ :=
  (A.submatrix id e).det

/-- A nonvanishing permutation term of the leading model gives a pairing of
the rows with columns of the same grade. This also proves total grade balance. -/
theorem total_grade_eq_of_nonsingular_model (e : ι ≃ κ)
    (A : Matrix ι κ ℝ) (gRow : ι → ℕ) (gCol : κ → ℕ)
    (hA : atlasDet e A ≠ 0)
    (hZero : ∀ r c, gRow r ≠ gCol c → A r c = 0) :
    (∑ r, gRow r) = ∑ c, gCol c := by
  classical
  have hTerm : ∃ σ : Equiv.Perm ι, ∏ i, A (σ i) (e i) ≠ 0 := by
    by_contra! h
    apply hA
    rw [atlasDet,Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    change (_ : ℝ) * (∏ i, A (σ i) (e i)) = 0
    rw [h σ,mul_zero]
  obtain ⟨σ,hσ⟩ := hTerm
  have hEq (i : ι) : gRow (σ i) = gCol (e i) := by
    by_contra hi
    exact hσ (Finset.prod_eq_zero (Finset.mem_univ i) (hZero _ _ hi))
  calc
    (∑ r, gRow r) = ∑ i, gRow (σ i) := (Equiv.sum_comp σ gRow).symm
    _ = ∑ i, gCol (e i) := Finset.sum_congr rfl (fun _ _ => hEq _)
    _ = ∑ c, gCol c := Equiv.sum_comp e gCol

/-- In the determinant expansion all possible terms that survive lower-grade
vanishing use equal-grade entries, since both lists have the same total grade. -/
theorem atlasDet_eq_of_grade_transfer (e : ι ≃ κ)
    (A B : Matrix ι κ ℝ) (gRow : ι → ℕ) (gCol : κ → ℕ)
    (hSum : (∑ r, gRow r) = ∑ c, gCol c)
    (hA : ∀ r c, gRow r < gCol c → A r c = 0)
    (hB : ∀ r c, gRow r < gCol c → B r c = 0)
    (hGrade : ∀ r c, gRow r = gCol c → A r c = B r c) :
    atlasDet e A = atlasDet e B := by
  classical
  rw [atlasDet,atlasDet,Matrix.det_apply',Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  change (∏ i, A (σ i) (e i)) = ∏ i, B (σ i) (e i)
  by_cases h : ∃ i, gRow (σ i) < gCol (e i)
  · obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hA _ _ hi),
      Finset.prod_eq_zero (Finset.mem_univ i) (hB _ _ hi)]
  · push_neg at h
    have hsum : (∑ i, gCol (e i)) = ∑ i, gRow (σ i) := by
      rw [Equiv.sum_comp e gCol,Equiv.sum_comp σ gRow,hSum]
    apply Finset.prod_congr rfl
    intro i _
    apply hGrade
    apply le_antisymm _ (h i)
    by_contra! hi
    have ht := Finset.sum_lt_sum (s := Finset.univ)
      (fun i _ => h i) ⟨i,Finset.mem_univ _,hi⟩
    omega

end PaperI.StrongAtlas
