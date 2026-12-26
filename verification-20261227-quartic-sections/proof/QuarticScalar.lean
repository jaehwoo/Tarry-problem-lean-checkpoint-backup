import QuarticBlocks

/-! II2835–2851. Order the input columns by increasing j, and the
output rows by decreasing transverse index. In sizes 2 and 3 this
is a single swap, in sizes 4 and 5 the two indicated swaps. -/
noncomputable section
open Equiv
namespace PaperII.Quartic

def det₂ (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (M.submatrix (swap 0 1) id).det
def det₃ (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (M.submatrix (swap 0 2) id).det
def det₄ (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (M.submatrix (swap 0 3 * swap 1 2 : Perm (Fin 4)) id).det
def det₅ (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  (M.submatrix (swap 0 4 * swap 1 3 : Perm (Fin 5)) id).det

private theorem two (M : Matrix (Fin 2) (Fin 2) ℝ) : det₂ M = -M.det := by
  rw [det₂, Matrix.det_permute, Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
  simp

private theorem three (M : Matrix (Fin 3) (Fin 3) ℝ) : det₃ M = -M.det := by
  rw [det₃, Matrix.det_permute, Perm.sign_swap (by decide : (0:Fin 3) ≠ 2)]
  simp

private theorem four (M : Matrix (Fin 4) (Fin 4) ℝ) : det₄ M = M.det := by
  rw [det₄, Matrix.det_permute, map_mul, Perm.sign_swap (by decide : (0:Fin 4) ≠ 3),
    Perm.sign_swap (by decide : (1:Fin 4) ≠ 2)]
  simp

private theorem five (M : Matrix (Fin 5) (Fin 5) ℝ) : det₅ M = M.det := by
  rw [det₅, Matrix.det_permute, map_mul, Perm.sign_swap (by decide : (0:Fin 5) ≠ 4),
    Perm.sign_swap (by decide : (1:Fin 5) ≠ 3)]
  simp

theorem small_blocks (a b : ℝ) :
    det₂ (scalarBlock 2 1 0 0 a b) = -1 ∧
    det₃ (scalarBlock 3 2 0 0 a b) = -4 ∧
    det₄ (scalarBlock 4 3 0 0 a b) = 18 ∧
    det₅ (scalarBlock 5 4 0 0 a b) = 96 := by
  rw [two,three,four,five]
  simp only [weighted_block]
  norm_num [Fin.prod_univ_succ,scalarFactor]

theorem weighted_blocks (q b : ℝ) :
    det₄ (scalarBlock 4 5 1 0 (q/2) b) = 15*q^4/8 ∧
    det₃ (scalarBlock 3 6 2 0 (q/2) b) = -3*q^6/16 ∧
    det₂ (scalarBlock 2 7 3 0 (q/2) b) = -7*q^6/64 ∧
    (scalarBlock 1 8 4 0 (q/2) b).det = q^4/2 := by
  rw [two,three,four]
  simp only [weighted_block]
  norm_num [Fin.prod_univ_succ,scalarFactor]
  repeat' apply And.intro
  all_goals ring

theorem grid_blocks (a b : ℝ) :
    det₄ (scalarBlock 4 5 1 1 a b) = 24*b^4 ∧
    det₃ (scalarBlock 3 6 2 2 a b) = -24*b^6 ∧
    det₂ (scalarBlock 2 7 3 3 a b) = -12*b^6 ∧
    (scalarBlock 1 8 4 4 a b).det = 4*b^4 := by
  rw [two,three,four]
  simp only [grid_block]
  norm_num [Fin.prod_univ_succ,scalarFactor]
  repeat' apply And.intro
  all_goals ring

def scalarProduct (a b : ℝ) (r : ℕ → ℕ) : ℝ :=
  det₂ (scalarBlock 2 1 0 0 a b) *
  det₃ (scalarBlock 3 2 0 0 a b) *
  det₄ (scalarBlock 4 3 0 0 a b) *
  det₅ (scalarBlock 5 4 0 0 a b) *
  det₄ (scalarBlock 4 5 1 (r 1) a b) *
  det₃ (scalarBlock 3 6 2 (r 2) a b) *
  det₂ (scalarBlock 2 7 3 (r 3) a b) *
  (scalarBlock 1 8 4 (r 4) a b).det

theorem scalar_determinants (q a b : ℝ) :
    scalarProduct (q/2) b (fun _ => 0) = 8505/64 * q^20 ∧
    scalarProduct a b id = 191102976 * b^20 := by
  constructor
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := small_blocks (q/2) b
    obtain ⟨h₅,h₆,h₇,h₈⟩ := weighted_blocks q b
    rw [scalarProduct,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
    ring
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := small_blocks a b
    obtain ⟨h₅,h₆,h₇,h₈⟩ := grid_blocks a b
    simp only [scalarProduct,id_eq,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
    ring

#print axioms small_blocks
#print axioms weighted_blocks
#print axioms grid_blocks
#print axioms scalar_determinants
end PaperII.Quartic
