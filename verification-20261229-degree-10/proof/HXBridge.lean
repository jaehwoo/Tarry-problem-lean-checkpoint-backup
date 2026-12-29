import HXLink
import HNOrdered
import HXScaleData

/-! The signed residue is recorded with the rational determinant in the
order of the supplementary input. No reversal of the rows is allowed. -/
namespace PaperII.Finite10
open PaperI
open PaperII.Finite78.LU (P reduced Verified modResidue)

def Witness (i : ℕ) : Prop :=
  ∃ A : List ℕ, checkMatrix i A = true ∧
    (reduced A : Matrix (Fin 285) (Fin 285) _).det =
       ((residue i*6^2145 : ℕ) : ZMod P)

theorem witness_of_signed {i r : ℕ} {A : List ℕ} (h : checkMatrix i A = true)
    (hr : residue i = r)
    (hd : (reduced A : Matrix (Fin 285) (Fin 285) _).det = ((r*6^2145 : ℕ) : ZMod P)) :
    Witness i := by
  refine ⟨A,h,?_⟩
  rw [hr]
  exact hd

theorem reuse {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ 22) (hj : 1 ≤ j ∧ j ≤ 22)
    (h : Witness i) (hr : residue i = residue j)
    (hm : Finite78.model i = Finite78.model j) (hd : rowDigits i = rowDigits j) :
    Witness j := by
  obtain ⟨A,ha,hb⟩ := h
  refine ⟨A,?_,hr ▸ hb⟩
  unfold checkMatrix checkColumn rawRow at ha ⊢
  simp only [hi,hj,if_true,hd,hm] at ha ⊢
  exact ha

theorem admissible (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    0 < residue i ∧ residue i < P ∧ (residue i * 6^2145)%P ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;> decide +kernel

theorem verify (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) (h : Witness i) :
    ∃ A, checkMatrix i A = true ∧ Verified 285 A 2145 (residue i) := by
  obtain ⟨A,ha,hb⟩ := h
  have hs := admissible i hi
  exact ⟨A,ha,hs.1,hs.2.1,hs.2.2,Or.inl hb⟩

theorem ordered (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) (h : Witness i) :
    Finite9.Signed.Ordered (rationalMinor i).det 2145 (residue i) := by
  obtain ⟨A,ha,hb⟩ := h
  exact @Finite9.Signed.link 285 A 2145 (residue i) (rationalMinor i)
    (fun j : Fin 285 => totalDegree (inputIndex j).val) hb degree_sum (@checked_entries i A hi ha)

#print axioms witness_of_signed
#print axioms reuse
#print axioms admissible
#print axioms verify
#print axioms ordered
end PaperII.Finite10
