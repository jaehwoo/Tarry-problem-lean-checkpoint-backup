import FGrade
import FData

/-! Supplement 871, 877–892. The specified 34 rows give exactly matching
input and output grades. The determinant identities allow arbitrary,
sample-dependent nuisance coordinates, including at the initial sample. -/
noncomputable section
open PaperI
open PaperII.DChart (inputIndex inputEquiv inputEquiv_apply inputExponentSums)
namespace PaperII.FChart

def inGrade (n : ℕ) (j : Fin 34) : ℕ :=
  ((inputIndex j).val 0).val*n + ((inputIndex j).val 1).val

def outGrade (m : Model) (i : Fin 34) : ℕ :=
  ((literalRows m i).2.val 1).val

def multiplicities (g : Fin 34 → ℕ) (k : Fin 5) : ℕ :=
  (Finset.univ.filter fun i => g i = k.val).card

theorem mixed_blocks :
    multiplicities (inGrade 1) = ![4,8,9,8,5] ∧
      multiplicities (outGrade .M5) = ![4,8,9,8,5] := by decide

theorem parab_blocks :
    multiplicities (inGrade 0) = ![14,10,6,3,1] ∧
      multiplicities (outGrade .P4) = ![14,10,6,3,1] := by decide

theorem input_grade (n : ℕ) : ∑ j, inGrade n j = 35*n+35 := by
  unfold inGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((inputIndex j).val 0).val) = 35 from congrFun inputExponentSums 0,
    show (∑ j, ((inputIndex j).val 1).val) = 35 from congrFun inputExponentSums 1]

theorem mixed_grade (h h' : Fin 5 → Fin 6 → ℝ) (ha : ∀ i, h i 0 = h' i 0)
    (hf : ∀ i, h i 5 = h' i 5) :
    (minorMatrix .M5 h).det = (minorMatrix .M5 h').det := by
  refine det_top _ _ (inGrade 1) (outGrade .M5) ?_ ?_
  · rw [input_grade]
    exact (congrFun (rowExponentSums .M5) 1).symm
  intro i j
  let t := (literalRows .M5 i).1
  exact Agree.affine (h t) (h' t) (hf t) (Agree.firstM _ _ (ha t))
    (literalRows .M5 i).2 (inputEquiv j)

theorem parab_grade (h h' : Fin 4 → Fin 6 → ℝ) (ha : ∀ i, h i 0 = 0)
    (ha' : ∀ i, h' i 0 = 0) (hb : ∀ i, h i 1 = h' i 1)
    (hc : ∀ i, h i 2 = h' i 2) (hf : ∀ i, h i 5 = h' i 5) :
    (minorMatrix .P4 h).det = (minorMatrix .P4 h').det := by
  refine det_top _ _ (inGrade 0) (outGrade .P4) ?_ ?_
  · rw [input_grade]
    exact (congrFun (rowExponentSums .P4) 1).symm
  intro i j
  let t := (literalRows .P4 i).1
  exact Agree.affine (h t) (h' t) (hf t)
    (Agree.firstP _ _ (ha t) (ha' t) (hb t) (hc t)) (literalRows .P4 i).2 (inputEquiv j)

#print axioms mixed_blocks
#print axioms parab_blocks
#print axioms input_grade
#print axioms mixed_grade
#print axioms parab_grade
end PaperII.FChart
