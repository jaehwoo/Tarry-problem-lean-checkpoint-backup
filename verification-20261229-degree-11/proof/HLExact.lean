import HLComplete

namespace PaperII.Finite11

theorem signed_minors (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    let q := (rationalMinor i).det
    CompleteMinor i ∧ IsUnit (q.den : ZMod 1000033) ∧ (q.num : ZMod 1000033) ≠ 0 ∧
      (q.num : ZMod 1000033) = (residue i : ZMod 1000033) * q.den := by
  have hm := complete_minor i hi
  exact ⟨hm, (canonical_residue hm).1,(canonical_residue hm).2.1, Finite9.Signed.numerator (ordered i hi (witness i hi))⟩

theorem weakest :
    let q := (rationalMinor 19).det
    IsUnit (q.den : ZMod 1000033) ∧ (q.num : ZMod 1000033) = 994638 * q.den := by
  have h := signed_minors 19 (by decide)
  refine ⟨h.2.1,?_⟩
  rw [h.2.2.2,case19.2.1,Nat.cast_ofNat]

#print axioms signed_minors
#print axioms weakest
end PaperII.Finite11
