import QuarticScalar

/-! II2851. A field correction supported three degrees below the
principal output survives as a strictly upper block. Use the ordinary
degrees 1 through 8, encoded as 0 through 7. -/
noncomputable section
open Finset
namespace PaperII.Quartic

abbrev Index (D : Fin 8 → ℕ) := Σ i : Fin 8, Fin (D i)

def blockIndex (D : Fin 8 → ℕ) (w : Fin 8) :
    Fin (D w) ≃ {i : Index D // i.1 = w} where
  toFun i := ⟨⟨w,i⟩,rfl⟩
  invFun i := i.property ▸ i.val.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨v,i⟩,h⟩
    change v = w at h
    subst v
    rfl

theorem corrected_det {D : Fin 8 → ℕ} (M : ∀ w, Matrix (Fin (D w)) (Fin (D w)) ℝ)
    (Z : Matrix (Index D) (Index D) ℝ)
    (hZ : ∀ i j, Z i j ≠ 0 → i.1.val + 3 = j.1.val) :
    (Matrix.blockDiagonal' M + Z).det = ∏ w, (M w).det := by
  have ht : Z.BlockTriangular Sigma.fst := by
    intro i j h
    change j.1.val < i.1.val at h
    by_contra hn
    have := hZ i j hn
    omega
  rw [((Matrix.blockTriangular_blockDiagonal' M).add ht).det_fintype]
  refine prod_congr rfl fun w _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (blockIndex D w)]
  congr 1
  ext i j
  change (Matrix.blockDiagonal' M + Z) ⟨w,i⟩ ⟨w,j⟩ = M w i j
  have he : Z ⟨w,i⟩ ⟨w,j⟩ = 0 := by
    by_contra hn
    have : w.val+3 = w.val := hZ _ _ hn
    omega
  rw [Matrix.add_apply, Matrix.blockDiagonal'_apply_eq, he, add_zero]

def dimension (d : Fin 8) : ℕ := min (d.val + 2) (8 - d.val)
abbrev Rows := Index dimension

theorem row_card : Fintype.card Rows = 24 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide

def principal (a b : ℝ) (r : ℕ → ℕ) (d : Fin 8) :
    Matrix (Fin (dimension d)) (Fin (dimension d)) ℝ :=
  (scalarBlock (dimension d) (d.val+1) (d.val-3) (r (d.val-3)) a b).submatrix Fin.rev id

#print axioms corrected_det
#print axioms row_card
end PaperII.Quartic
