import HLSharp
import HLMatch01
import HLSign01
import HLMatch02
import HLSign02
import HLMatch03
import HLSign03
import HLMatch04
import HLSign04
import HLMatch05
import HLSign05
import HLMatch06
import HLSign06
import HLMatch07
import HLSign07
import HLMatch08
import HLSign08
import HLMatch09
import HLSign09
import HLMatch10
import HLSign10
import HLMatch12
import HLSign12
import HLMatch13
import HLSign13
import HLMatch14
import HLSign14
import HLMatch15
import HLSign15
import HLMatch16
import HLSign16
import HLMatch17
import HLSign17
import HLMatch19
import HLSign19
import HLMatch20
import HLSign20
import HLMatch22
import HLSign22

namespace PaperII.Finite11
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
    ∃ A, checkMatrix i A = true ∧ Verified 363 A 3003 (residue i) :=
  verify i hi (witness i hi)

theorem all_det (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    modResidue (rationalMinor i).det (residue i) := by
  obtain ⟨_,hm,hd⟩ := certificates i hi
  exact checked_det hi hm hd

#print axioms witness
#print axioms certificates
#print axioms all_det
end PaperII.Finite11
