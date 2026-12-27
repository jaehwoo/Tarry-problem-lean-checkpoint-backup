import HELU7_01
import HEMatch7_01
import HELU7_02
import HEMatch7_02
import HELU7_03
import HEMatch7_03
import HELU7_04
import HEMatch7_04
import HELU7_05
import HEMatch7_05
import HELU7_06
import HEMatch7_06
import HELU7_07
import HEMatch7_07
import HELU7_08
import HEMatch7_08
import HELU7_09
import HEMatch7_09
import HELU7_10
import HEMatch7_10
import HELU7_11
import HEMatch7_11
import HELU7_12
import HEMatch7_12
import HELU7_13
import HEMatch7_13
import HELU7_14
import HEMatch7_14
import HELU7_15
import HEMatch7_15
import HELU7_16
import HEMatch7_16
import HELU7_17
import HEMatch7_17
import HELU7_18
import HEMatch7_18
import HELU7_19
import HEMatch7_19
import HELU7_20
import HEMatch7_20
import HELU7_21
import HEMatch7_21
import HELU7_22
import HEMatch7_22
import HELU8_01
import HEMatch8_01
import HELU8_02
import HEMatch8_02
import HELU8_03
import HEMatch8_03
import HELU8_04
import HEMatch8_04
import HELU8_05
import HEMatch8_05
import HELU8_06
import HEMatch8_06
import HELU8_07
import HEMatch8_07
import HELU8_08
import HEMatch8_08
import HELU8_09
import HEMatch8_09
import HELU8_10
import HEMatch8_10
import HELU8_11
import HEMatch8_11
import HELU8_12
import HEMatch8_12
import HELU8_13
import HEMatch8_13
import HELU8_14
import HEMatch8_14
import HELU8_15
import HEMatch8_15
import HELU8_16
import HEMatch8_16
import HELU8_17
import HEMatch8_17
import HELU8_18
import HEMatch8_18
import HELU8_19
import HEMatch8_19
import HELU8_20
import HEMatch8_20
import HELU8_21
import HEMatch8_21
import HELU8_22
import HEMatch8_22
import HEModel

/-! II1470. In each branch the matrix checked against coefficient
extraction is the very same matrix whose two triangular factors are
checked over the residue ring. The case numbers remain one-based. -/
namespace PaperII.Finite78
open PaperI

theorem certificates (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    ∃ A, checkMatrix k i A = true ∧
      LU.Verified (size78 k) A (3*chi k) (residue k i) := by
  obtain ⟨h₁,h₂⟩ := hi
  rcases hk with rfl | rfl <;> interval_cases i
  · exact ⟨C7_01.A,C7_01.matched,C7_01.cert⟩
  · exact ⟨C7_02.A,C7_02.matched,C7_02.cert⟩
  · exact ⟨C7_03.A,C7_03.matched,C7_03.cert⟩
  · exact ⟨C7_04.A,C7_04.matched,C7_04.cert⟩
  · exact ⟨C7_05.A,C7_05.matched,C7_05.cert⟩
  · exact ⟨C7_06.A,C7_06.matched,C7_06.cert⟩
  · exact ⟨C7_07.A,C7_07.matched,C7_07.cert⟩
  · exact ⟨C7_08.A,C7_08.matched,C7_08.cert⟩
  · exact ⟨C7_09.A,C7_09.matched,C7_09.cert⟩
  · exact ⟨C7_10.A,C7_10.matched,C7_10.cert⟩
  · exact ⟨C7_11.A,C7_11.matched,C7_11.cert⟩
  · exact ⟨C7_12.A,C7_12.matched,C7_12.cert⟩
  · exact ⟨C7_13.A,C7_13.matched,C7_13.cert⟩
  · exact ⟨C7_14.A,C7_14.matched,C7_14.cert⟩
  · exact ⟨C7_15.A,C7_15.matched,C7_15.cert⟩
  · exact ⟨C7_16.A,C7_16.matched,C7_16.cert⟩
  · exact ⟨C7_17.A,C7_17.matched,C7_17.cert⟩
  · exact ⟨C7_18.A,C7_18.matched,C7_18.cert⟩
  · exact ⟨C7_19.A,C7_19.matched,C7_19.cert⟩
  · exact ⟨C7_20.A,C7_20.matched,C7_20.cert⟩
  · exact ⟨C7_21.A,C7_21.matched,C7_21.cert⟩
  · exact ⟨C7_22.A,C7_22.matched,C7_22.cert⟩
  · exact ⟨C8_01.A,C8_01.matched,C8_01.cert⟩
  · exact ⟨C8_02.A,C8_02.matched,C8_02.cert⟩
  · exact ⟨C8_03.A,C8_03.matched,C8_03.cert⟩
  · exact ⟨C8_04.A,C8_04.matched,C8_04.cert⟩
  · exact ⟨C8_05.A,C8_05.matched,C8_05.cert⟩
  · exact ⟨C8_06.A,C8_06.matched,C8_06.cert⟩
  · exact ⟨C8_07.A,C8_07.matched,C8_07.cert⟩
  · exact ⟨C8_08.A,C8_08.matched,C8_08.cert⟩
  · exact ⟨C8_09.A,C8_09.matched,C8_09.cert⟩
  · exact ⟨C8_10.A,C8_10.matched,C8_10.cert⟩
  · exact ⟨C8_11.A,C8_11.matched,C8_11.cert⟩
  · exact ⟨C8_12.A,C8_12.matched,C8_12.cert⟩
  · exact ⟨C8_13.A,C8_13.matched,C8_13.cert⟩
  · exact ⟨C8_14.A,C8_14.matched,C8_14.cert⟩
  · exact ⟨C8_15.A,C8_15.matched,C8_15.cert⟩
  · exact ⟨C8_16.A,C8_16.matched,C8_16.cert⟩
  · exact ⟨C8_17.A,C8_17.matched,C8_17.cert⟩
  · exact ⟨C8_18.A,C8_18.matched,C8_18.cert⟩
  · exact ⟨C8_19.A,C8_19.matched,C8_19.cert⟩
  · exact ⟨C8_20.A,C8_20.matched,C8_20.cert⟩
  · exact ⟨C8_21.A,C8_21.matched,C8_21.cert⟩
  · exact ⟨C8_22.A,C8_22.matched,C8_22.cert⟩

theorem all_det (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    LU.modResidue (rationalMinor k i).det (residue k i) := by
  obtain ⟨_,hM,hD⟩ := certificates k i hk hi
  exact checked_det hk hi hM hD

#print axioms certificates
#print axioms all_det
end PaperII.Finite78

