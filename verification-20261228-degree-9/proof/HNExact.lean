import HNSigned01
import HNSigned02
import HNSigned03
import HNSigned04
import HNSigned05
import HNSigned06
import HNSigned07
import HNSigned08
import HNSigned09
import HNSigned10
import HNSigned11
import HNSigned12
import HNSigned13
import HNSigned14
import HNSigned15
import HNSigned16
import HNSigned17
import HNSigned18
import HNSigned19
import HNSigned20
import HNSigned21
import HNSigned22
import HNOrdered
import HNComplete

/-! The determinants below are evaluated in the original row order. -/
namespace PaperII.Finite9.Signed
open PaperII.Finite78.LU (P reduced)

theorem align8 {i r : ℕ} {A : List ℕ} (hr : Finite78.residue 8 i = r)
    (h : (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((r*6^990 : ℕ) : ZMod P)) :
    (reduced A : Matrix (Fin (Finite78.size78 8)) (Fin (Finite78.size78 8)) _).det =
      ((Finite78.residue 8 i*6^(3*PaperI.chi 8) : ℕ) : ZMod P) := by
  rw [show Finite78.size78 8 = 164 by decide,hr,show 3*PaperI.chi 8 = 990 by decide]
  exact h

theorem align9 {i r : ℕ} {A : List ℕ} (hr : topResidue i = r)
    (h : (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((r*6^495 : ℕ) : ZMod P)) :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det =
      ((topResidue i*6^495 : ℕ) : ZMod P) := by rw [hr]; exact h

theorem reuse {i : ℕ} {A B : List ℕ} (h : Finite78.checkMatrix 8 i A = true) (he : A = B) :
    Finite78.checkMatrix 8 i B = true := he ▸ h

#print axioms reuse

theorem witness (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    (∃ A, Finite78.checkMatrix 8 i A = true ∧
      (reduced A : Matrix (Fin (Finite78.size78 8)) (Fin (Finite78.size78 8)) _).det =
        ((Finite78.residue 8 i*6^(3*PaperI.chi 8) : ℕ) : ZMod P)) ∧
    (∃ B, checkMatrix i B = true ∧
      (reduced B : Matrix (Fin 55) (Fin 55) _).det =
        ((topResidue i*6^495 : ℕ) : ZMod P)) := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i
  · exact ⟨⟨Finite78.C8_01.A,Finite78.C8_01.matched,(align8 (i := 1) (r := _) (by rfl) S01.ordered8)⟩,⟨C01.A,C01.matched,(align9 (i := 1) (r := _) (by rfl) S01.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_02.A,Finite78.C8_02.matched,(align8 (i := 2) (r := _) (by rfl) S02.ordered8)⟩,⟨C02.A,C02.matched,(align9 (i := 2) (r := _) (by rfl) S02.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_03.A,Finite78.C8_03.matched,(align8 (i := 3) (r := _) (by rfl) S03.ordered8)⟩,⟨C03.A,C03.matched,(align9 (i := 3) (r := _) (by rfl) S03.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_04.A,Finite78.C8_04.matched,(align8 (i := 4) (r := _) (by rfl) S04.ordered8)⟩,⟨C04.A,C04.matched,(align9 (i := 4) (r := _) (by rfl) S04.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_05.A,Finite78.C8_05.matched,(align8 (i := 5) (r := _) (by rfl) S05.ordered8)⟩,⟨C05.A,C05.matched,(align9 (i := 5) (r := _) (by rfl) S05.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_06.A,Finite78.C8_06.matched,(align8 (i := 6) (r := _) (by rfl) S06.ordered8)⟩,⟨C06.A,C06.matched,(align9 (i := 6) (r := _) (by rfl) S06.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_07.A,Finite78.C8_07.matched,(align8 (i := 7) (r := _) (by rfl) S07.ordered8)⟩,⟨C07.A,C07.matched,(align9 (i := 7) (r := _) (by rfl) S07.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_08.A,Finite78.C8_08.matched,(align8 (i := 8) (r := _) (by rfl) S08.ordered8)⟩,⟨C08.A,C08.matched,(align9 (i := 8) (r := _) (by rfl) S08.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_09.A,Finite78.C8_09.matched,(align8 (i := 9) (r := _) (by rfl) S09.ordered8)⟩,⟨C09.A,C09.matched,(align9 (i := 9) (r := _) (by rfl) S09.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_10.A,Finite78.C8_10.matched,(align8 (i := 10) (r := _) (by rfl) S10.ordered8)⟩,⟨C10.A,C10.matched,(align9 (i := 10) (r := _) (by rfl) S10.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_10.A,reuse Finite78.C8_11.matched (by rfl),(align8 (i := 11) (r := 20247) (by rfl) S11.ordered8)⟩,⟨C11.A,C11.matched,(align9 (i := 11) (r := _) (by rfl) S11.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_12.A,Finite78.C8_12.matched,(align8 (i := 12) (r := _) (by rfl) S12.ordered8)⟩,⟨C12.A,C12.matched,(align9 (i := 12) (r := _) (by rfl) S12.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_13.A,Finite78.C8_13.matched,(align8 (i := 13) (r := _) (by rfl) S13.ordered8)⟩,⟨C13.A,C13.matched,(align9 (i := 13) (r := _) (by rfl) S13.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_14.A,Finite78.C8_14.matched,(align8 (i := 14) (r := _) (by rfl) S14.ordered8)⟩,⟨C14.A,C14.matched,(align9 (i := 14) (r := _) (by rfl) S14.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_15.A,Finite78.C8_15.matched,(align8 (i := 15) (r := _) (by rfl) S15.ordered8)⟩,⟨C15.A,C15.matched,(align9 (i := 15) (r := _) (by rfl) S15.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_16.A,Finite78.C8_16.matched,(align8 (i := 16) (r := _) (by rfl) S16.ordered8)⟩,⟨C16.A,C16.matched,(align9 (i := 16) (r := _) (by rfl) S16.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_17.A,Finite78.C8_17.matched,(align8 (i := 17) (r := _) (by rfl) S17.ordered8)⟩,⟨C17.A,C17.matched,(align9 (i := 17) (r := _) (by rfl) S17.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_17.A,reuse Finite78.C8_18.matched (by rfl),(align8 (i := 18) (r := 20247) (by rfl) S18.ordered8)⟩,⟨C18.A,C18.matched,(align9 (i := 18) (r := _) (by rfl) S18.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_19.A,Finite78.C8_19.matched,(align8 (i := 19) (r := _) (by rfl) S19.ordered8)⟩,⟨C19.A,C19.matched,(align9 (i := 19) (r := _) (by rfl) S19.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_20.A,Finite78.C8_20.matched,(align8 (i := 20) (r := _) (by rfl) S20.ordered8)⟩,⟨C20.A,C20.matched,(align9 (i := 20) (r := _) (by rfl) S20.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_07.A,reuse Finite78.C8_21.matched (by rfl),(align8 (i := 21) (r := 229701) (by rfl) S21.ordered8)⟩,⟨C21.A,C21.matched,(align9 (i := 21) (r := _) (by rfl) S21.ordered9)⟩⟩
  · exact ⟨⟨Finite78.C8_22.A,Finite78.C8_22.matched,(align8 (i := 22) (r := _) (by rfl) S22.ordered8)⟩,⟨C22.A,C22.matched,(align9 (i := 22) (r := _) (by rfl) S22.ordered9)⟩⟩

theorem ordered (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    Ordered (rationalMinor i).det 1485 (residue i) := by
  obtain ⟨⟨A,hA,h₁⟩,⟨B,hB,h₂⟩⟩ := witness i hi
  have h₃ := link h₁ (Finite78.degree_sum 8 (by decide))
    (Finite78.checked_entries (by decide : 8 = 7 ∨ 8 = 8) hi hA)
  have h₄ := link h₂ degree_sum (checked_entries hi hB)
  have hp := residue_product i hi
  rw [lift_det,show 1485 = 3 * PaperI.chi 8 + 495 by decide]
  exact multiply h₃ h₄ hp.2.2 hp.2.1

theorem signed_minors (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    let q := (rationalMinor i).det
    CompleteMinor i ∧ IsUnit (q.den : ZMod 1000033) ∧ (q.num : ZMod 1000033) ≠ 0 ∧
      (q.num : ZMod 1000033) = (residue i : ZMod 1000033) * q.den := by
  have hm := complete_minor i hi
  exact ⟨hm, (canonical_residue hm).1,(canonical_residue hm).2.1, numerator (ordered i hi)⟩

theorem weakest :
    let q := (rationalMinor 20).det
    IsUnit (q.den : ZMod 1000033) ∧ (q.num : ZMod 1000033) = 531495 * q.den := by
  have h := signed_minors 20 (by decide)
  refine ⟨h.2.1,?_⟩
  rw [h.2.2.2,case20.2.1,Nat.cast_ofNat]

#print axioms align8
#print axioms align9
#print axioms witness
#print axioms ordered
#print axioms signed_minors
#print axioms weakest
end PaperII.Finite9.Signed
