import HLCore
import HLBridge
import HLSign19
import HLMatch19
import HLObstruction

/-! II1593 and the minimum in the degree-eleven table. Test homogeneous extension
of the degree-ten rows at the new minimizing vertex for case 20. Identify the
case and scale coordinates attaining the overall minimum. -/
namespace PaperII.Finite11

theorem new_case20 {S : Finset Finite9.ExtensionRow}
    (h : HomogeneousEleven S) (hn : S.card = 78) :
    actualExponent 20 0 1 0 = 1154 ∧ outputSums 20 ≠ case20Appended S := by
  have he : actualExponent 20 0 1 0 = 1154 := by
    rw [actual_eq 20 (by decide)]
    exact case20.2.2.2.2.1
  refine ⟨he,?_⟩
  intro hS
  unfold actualExponent at he
  rw [hS] at he
  have hle := (case20_extension_ceiling h hn).2.1
  rw [he] at hle
  norm_num at hle

theorem limiting_witness : Witness 19 :=
  witness_of_signed C19.matched (by rfl) C19.ordered

theorem binding_case {i : ℕ} (hi : 1 ≤ i ∧ i ≤ 22) {x y z : ℝ}
    (hr : Finite78.region i x y z) :
    actualExponent i x y z = 1139 ↔
      i = 19 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ CompleteMinor i ∧
      ((rationalMinor i).det.num : ZMod 1000033) = 994638 * (rationalMinor i).det.den := by
  rw [actual_eq i hi, sharp_iff hi.1 hi.2 hr]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨A,ha,hb⟩ := verify 19 (by decide) limiting_witness
    refine ⟨rfl,rfl,rfl,rfl,minor_of_residue 19 (by decide) (checked_det (by decide) ha hb),?_⟩
    have hs := Finite9.Signed.numerator (ordered 19 (by decide) limiting_witness)
    rw [case19.2.1,Nat.cast_ofNat] at hs
    exact hs
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

#print axioms new_case20
#print axioms limiting_witness
#print axioms binding_case
end PaperII.Finite11
