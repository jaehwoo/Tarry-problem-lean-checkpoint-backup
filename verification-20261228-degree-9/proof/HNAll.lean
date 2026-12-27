import HNCase01
import HNCase02
import HNCase03
import HNCase04
import HNCase05
import HNCase06
import HNCase07
import HNCase08
import HNCase09
import HNCase10
import HNCase11
import HNCase12
import HNCase13
import HNCase14
import HNCase15
import HNCase16
import HNCase17
import HNCase18
import HNCase19
import HNCase20
import HNCase21
import HNCase22
import HNLift
import HNScaleData
import HEAll

namespace PaperII.Finite9
def topResidue : ℕ → ℕ
  | 1 => 229043
  | 2 => 522586
  | 3 => 679496
  | 4 => 814480
  | 5 => 296875
  | 6 => 977270
  | 7 => 679496
  | 8 => 40713
  | 9 => 312469
  | 10 => 679496
  | 11 => 679496
  | 12 => 320537
  | 13 => 320537
  | 14 => 229043
  | 15 => 254242
  | 16 => 522586
  | 17 => 320537
  | 18 => 320537
  | 19 => 229043
  | 20 => 185553
  | 21 => 679496
  | 22 => 40713
  | _ => 0

theorem certificates (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    ∃ A, checkMatrix i A = true ∧ Finite78.LU.Verified 55 A 495 (topResidue i) := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i
  · exact ⟨C01.A,C01.matched,C01.cert⟩
  · exact ⟨C02.A,C02.matched,C02.cert⟩
  · exact ⟨C03.A,C03.matched,C03.cert⟩
  · exact ⟨C04.A,C04.matched,C04.cert⟩
  · exact ⟨C05.A,C05.matched,C05.cert⟩
  · exact ⟨C06.A,C06.matched,C06.cert⟩
  · exact ⟨C07.A,C07.matched,C07.cert⟩
  · exact ⟨C08.A,C08.matched,C08.cert⟩
  · exact ⟨C09.A,C09.matched,C09.cert⟩
  · exact ⟨C10.A,C10.matched,C10.cert⟩
  · exact ⟨C11.A,C11.matched,C11.cert⟩
  · exact ⟨C12.A,C12.matched,C12.cert⟩
  · exact ⟨C13.A,C13.matched,C13.cert⟩
  · exact ⟨C14.A,C14.matched,C14.cert⟩
  · exact ⟨C15.A,C15.matched,C15.cert⟩
  · exact ⟨C16.A,C16.matched,C16.cert⟩
  · exact ⟨C17.A,C17.matched,C17.cert⟩
  · exact ⟨C18.A,C18.matched,C18.cert⟩
  · exact ⟨C19.A,C19.matched,C19.cert⟩
  · exact ⟨C20.A,C20.matched,C20.cert⟩
  · exact ⟨C21.A,C21.matched,C21.cert⟩
  · exact ⟨C22.A,C22.matched,C22.cert⟩

theorem residue_product (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    0 < residue i ∧ residue i < 1000033 ∧
      Finite78.residue 8 i * topResidue i % 1000033 = residue i := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;> decide +kernel

theorem top_det (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    Finite78.LU.modResidue (topQ i).det (topResidue i) := by
  obtain ⟨_,hm,hd⟩ := certificates i hi
  exact checked_det hi hm hd

theorem all_det (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    Finite78.LU.modResidue (rationalMinor i).det (residue i) := by
  rw [lift_det]
  exact product_residue (Finite78.all_det 8 i (by decide) hi) (top_det i hi)
    (residue_product i hi)

#print axioms certificates
#print axioms residue_product
#print axioms top_det
#print axioms all_det
end PaperII.Finite9
