import HNModel
import HEBlocks

/-! II1567–1587. The original rows and the homogeneous rows are kept in
their prescribed order. Translations disappear from the homogeneous block. -/
namespace PaperII.Finite9
open PaperI
open PaperII.Finite78 (rationalEntry rationalEntry_cast_entry modelQ model block_entry)

theorem promoted_entry (g : Fin 6 → ℚ) (ν μ : MonomialIndex 8) :
    rationalEntry g (promote ν) (promote μ) = rationalEntry g ν μ := by
  exact (Finite78.treeEntry_eq g (promote ν) (promote μ)).symm.trans (Finite78.treeEntry_eq g ν μ)

theorem low_zero (g : Fin 6 → ℚ) (ν : MonomialIndex 9)
    (hn : totalDegree ν.val = 9) (μ : MonomialIndex 8) :
    rationalEntry g ν (promote μ) = 0 := by
  let f : Fin 6 → ℝ := fun a => g a
  have ha : Finite78.BlockAgreement 1 f f := ⟨rfl,rfl,rfl⟩
  have ht : Finite78.requiredGrade 1 (promote μ) < Finite78.requiredGrade 1 ν := by
    change totalDegree (promote μ).val < totalDegree ν.val
    rw [promote_degree,hn]
    exact Nat.lt_succ_of_le μ.property.2
  have hz : (rationalEntry g ν (promote μ) : ℝ) = 0 := by
    rw [rationalEntry_cast_entry]
    exact (block_entry (by decide) ha ν (promote μ) ht.le).2 ht
  exact_mod_cast hz

theorem homogeneous (g h : Fin 6 → ℚ) (ha : g 0 = h 0 ∧ g 1 = h 1 ∧ g 3 = h 3)
    (ν μ : MonomialIndex 9) (hn : totalDegree ν.val = 9) (hm : totalDegree μ.val = 9) :
    rationalEntry g ν μ = rationalEntry h ν μ := by
  have hb : Finite78.BlockAgreement 1 (fun a => (g a : ℝ)) (fun a => (h a : ℝ)) :=
    ⟨congrArg (Rat.cast : ℚ → ℝ) ha.1,congrArg (Rat.cast : ℚ → ℝ) ha.2.1,congrArg (Rat.cast : ℚ → ℝ) ha.2.2⟩
  have ht : Finite78.requiredGrade 1 μ ≤ Finite78.requiredGrade 1 ν :=
    (hm.trans hn.symm).le
  have he : (rationalEntry g ν μ : ℝ) = (rationalEntry h ν μ : ℝ) := by
    rw [rationalEntry_cast_entry,rationalEntry_cast_entry]
    exact (block_entry (by decide) hb ν μ ht).1
  exact_mod_cast he

theorem split_det {n m : ℕ}
    (M : Matrix ((Fin n) ⊕ (Fin m)) ((Fin n) ⊕ (Fin m)) ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (D : Matrix (Fin m) (Fin m) ℚ)
    (haa : ∀ i j, M (.inl i) (.inl j) = A i j)
    (haz : ∀ i j, M (.inr i) (.inl j) = 0)
    (hdd : ∀ i j, M (.inr i) (.inr j) = D i j) :
    M.det = A.det * D.det := by
  let B : Matrix (Fin n) (Fin m) ℚ := M.submatrix Sum.inl Sum.inr
  have he : M = Matrix.fromBlocks A B 0 D := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · exact haa i j
    · rfl
    · exact haz i j
    · exact hdd i j
  rw [he,Matrix.det_fromBlocks_zero₂₁]

theorem lift_det (i : ℕ) :
    (rationalMinor i).det = (Finite78.rationalMinor 8 i).det * (topQ i).det := by
  have he := split_det (n := Finite78.size78 8) (m := 55) (rationalMinor i)
    (Finite78.rationalMinor 8 i) (topQ i)
    (fun r j => promoted_entry (modelQ (model i) (Finite78.literalRows 8 i r).1)
      (Finite78.literalRows 8 i r).2 (Finite78.inputIndex 8 j))
    (fun r j => low_zero (modelQ (model i) (literalRows i r).1) (literalRows i r).2
      (row_degree i r) (Finite78.inputIndex 8 j))
    (fun _ _ => rfl)
  unfold Full
  exact he

theorem product_residue {q q' : ℚ} {a b r : ℕ}
    (ha : Finite78.LU.modResidue q a) (hb : Finite78.LU.modResidue q' b)
    (hr : 0 < r ∧ r < 1000033 ∧ a*b % 1000033 = r) :
    Finite78.LU.modResidue (q*q') r := by
  obtain ⟨na,_,_,u,s,hu,heu⟩ := ha
  obtain ⟨nb,_,_,v,t,hv,hev⟩ := hb
  refine ⟨mul_ne_zero na nb,hr.1,hr.2.1,u*v,s+t,?_,?_⟩
  · rw [pow_add,mul_mul_mul_comm,hu,hv,Int.cast_mul]
  · have he : (a : ZMod 1000033) * b = r := by
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hr.2.2.trans (Nat.mod_eq_of_lt hr.2.1).symm)
    rw [Int.cast_mul,pow_add,← he,mul_mul_mul_comm (a : ZMod 1000033) b]
    rcases heu with h|h <;> rcases hev with g|g <;> rw [h,g]
    · exact Or.inl rfl
    · exact Or.inr (mul_neg _ _)
    · exact Or.inr (neg_mul _ _)
    · exact Or.inl (neg_mul_neg _ _)

#print axioms promoted_entry
#print axioms low_zero
#print axioms homogeneous
#print axioms split_det
#print axioms lift_det
#print axioms product_residue
end PaperII.Finite9
