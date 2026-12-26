import QuarticCorrection

/-! II2833–2851. Both 24-row determinants, including every correction
of the prescribed ordinary degree. The hypotheses concern only the
support of that correction, not the size of its coefficients. -/
noncomputable section
open Equiv Finset
namespace PaperII.Quartic

private def ordered {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :=
  (M.submatrix Fin.rev id).det

private theorem order_one (M : Matrix (Fin 1) (Fin 1) ℝ) : ordered M = M.det := by
  have h : (Fin.rev : Fin 1 → Fin 1) = id := by funext i; fin_cases i; rfl
  rw [ordered,h]
  rfl

private theorem order_two (M : Matrix (Fin 2) (Fin 2) ℝ) : ordered M = det₂ M := by
  have h : (Fin.rev : Fin 2 → Fin 2) = ⇑(swap 0 1) := by
    funext i
    fin_cases i <;> decide
  rw [ordered,h]
  rfl

private theorem order_three (M : Matrix (Fin 3) (Fin 3) ℝ) : ordered M = det₃ M := by
  have h : (Fin.rev : Fin 3 → Fin 3) = ⇑(swap 0 2) := by
    funext i
    fin_cases i <;> decide
  rw [ordered,h]
  rfl

private theorem order_four (M : Matrix (Fin 4) (Fin 4) ℝ) : ordered M = det₄ M := by
  have h : (Fin.rev : Fin 4 → Fin 4) = ⇑(swap 0 3 * swap 1 2 : Perm (Fin 4)) := by
    funext i
    fin_cases i <;> decide
  rw [ordered,h]
  rfl

private theorem order_five (M : Matrix (Fin 5) (Fin 5) ℝ) : ordered M = det₅ M := by
  have h : (Fin.rev : Fin 5 → Fin 5) = ⇑(swap 0 4 * swap 1 3 : Perm (Fin 5)) := by
    funext i
    fin_cases i <;> decide
  rw [ordered,h,det₅]

private def entry (n w k j : ℕ) (a b : ℝ) := ordered (scalarBlock n w k j a b)

private theorem entry_eq (a b : ℝ) (r : ℕ → ℕ) (w : Fin 8) :
    (principal a b r w).det = entry (dimension w) (w.val+1) (w.val-3) (r (w.val-3)) a b := by
  unfold principal entry ordered
  rfl

private theorem eight (f : Fin 8 → ℝ) :
    (∏ w, f w) = f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7)))))) := by
  simp only [Fin.prod_univ_succ,univ_eq_empty,prod_empty,mul_one]
  rfl

theorem principal_product (a b : ℝ) (r : ℕ → ℕ) (hr : r 0 = 0) :
    ∏ w, (principal a b r w).det = scalarProduct a b r := by
  rw [eight]
  simp only [entry_eq]
  change entry 2 1 0 (r 0) a b *
    (entry 3 2 0 (r 0) a b *
    (entry 4 3 0 (r 0) a b *
    (entry 5 4 0 (r 0) a b *
    (entry 4 5 1 (r 1) a b *
    (entry 3 6 2 (r 2) a b *
    (entry 2 7 3 (r 3) a b *
    entry 1 8 4 (r 4) a b)))))) = _
  simp only [entry,hr,order_one,order_two,order_three,order_four,order_five,scalarProduct,mul_assoc]

theorem full_determinants (q a b b' : ℝ) (W G : Matrix Rows Rows ℝ)
    (hw : ∀ i j, W i j ≠ 0 → i.1.val + 3 = j.1.val)
    (hg : ∀ i j, G i j ≠ 0 → i.1.val + 3 = j.1.val) :
    (Matrix.blockDiagonal' (principal (q/2) b (fun _ => 0)) + W).det = 8505/64 * q^20 ∧
    (Matrix.blockDiagonal' (principal a b' id) + G).det = 191102976 * b'^20 := by
  rw [corrected_det _ _ hw,corrected_det _ _ hg,
    principal_product _ _ (fun _ => 0) rfl,principal_product _ _ id rfl]
  exact ⟨(scalar_determinants q a b).1,(scalar_determinants q a b').2⟩

#print axioms principal_product
#print axioms full_determinants
end PaperII.Quartic
