import HXSharp
import HXMatch01
import HXSign01
import HXMatch02
import HXSign02
import HXMatch03
import HXSign03
import HXMatch04
import HXSign04
import HXMatch05
import HXSign05
import HXMatch06
import HXSign06
import HXMatch07
import HXSign07
import HXMatch08
import HXSign08
import HXMatch09
import HXSign09
import HXMatch10
import HXSign10
import HXMatch12
import HXSign12
import HXMatch13
import HXSign13
import HXMatch14
import HXSign14
import HXMatch15
import HXSign15
import HXMatch16
import HXSign16
import HXMatch17
import HXSign17
import HXMatch19
import HXSign19
import HXMatch20
import HXSign20
import HXMatch22
import HXSign22

namespace PaperII.Finite10
open PaperII.Finite78.LU (Verified modResidue P)

theorem witness (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) : Witness i := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i
  · exact witness_of_signed C01.matched (by rfl) C01.ordered
  · exact witness_of_signed C02.matched (by rfl) C02.ordered
  · exact witness_of_signed C03.matched (by rfl) C03.ordered
  · exact witness_of_signed C04.matched (by rfl) C04.ordered
  · exact witness_of_signed C05.matched (by rfl) C05.ordered
  · exact witness_of_signed C06.matched (by rfl) C06.ordered
  · exact witness_of_signed C07.matched (by rfl) C07.ordered
  · exact witness_of_signed C08.matched (by rfl) C08.ordered
  · exact witness_of_signed C09.matched (by rfl) C09.ordered
  · exact witness_of_signed C10.matched (by rfl) C10.ordered
  · exact reuse (i := 10) (by decide) (by decide) (witness_of_signed C10.matched (by rfl) C10.ordered) rfl rfl rfl
  · exact witness_of_signed C12.matched (by rfl) C12.ordered
  · exact witness_of_signed C13.matched (by rfl) C13.ordered
  · exact witness_of_signed C14.matched (by rfl) C14.ordered
  · exact witness_of_signed C15.matched (by rfl) C15.ordered
  · exact witness_of_signed C16.matched (by rfl) C16.ordered
  · exact witness_of_signed C17.matched (by rfl) C17.ordered
  · exact reuse (i := 17) (by decide) (by decide) (witness_of_signed C17.matched (by rfl) C17.ordered) rfl rfl rfl
  · exact limiting_witness
  · exact witness_of_signed C20.matched (by rfl) C20.ordered
  · exact reuse (i := 7) (by decide) (by decide) (witness_of_signed C07.matched (by rfl) C07.ordered) rfl rfl rfl
  · exact witness_of_signed C22.matched (by rfl) C22.ordered

theorem certificates (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    ∃ A, checkMatrix i A = true ∧ Verified 285 A 2145 (residue i) :=
  verify i hi (witness i hi)

theorem all_det (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    modResidue (rationalMinor i).det (residue i) := by
  obtain ⟨_,hm,hd⟩ := certificates i hi
  exact checked_det hi hm hd

#print axioms witness
#print axioms certificates
#print axioms all_det
end PaperII.Finite10
