import AGrade

/-! Supplement 871, 915–928. The diagonal blocks preserve the listed
coordinates independently for each sample, including sample zero. -/
noncomputable section
open PaperI
open PaperII.DChart (inputIndex inputEquiv inputExponentSums)
open PaperII.FChart (det_top)
namespace PaperII.AChart

def inGrade (b : ℕ) (j : Fin 34) : ℕ :=
  ((inputIndex j).val 0).val*b + ((inputIndex j).val 2).val

def outGrade (b : ℕ) (m : Model) (i : Fin 34) : ℕ :=
  ((literalRows m i).2.val 0).val*b + ((literalRows m i).2.val 2).val

def multiplicities (g : Fin 34 → ℕ) (k : Fin 5) : ℕ :=
  (Finset.univ.filter fun i => g i = k.val).card

theorem parab_blocks :
    multiplicities (inGrade 0) = ![14,10,6,3,1] ∧
    multiplicities (outGrade 0 .Pa) = ![14,10,6,3,1] := by decide

theorem mixed_blocks :
    multiplicities (inGrade 1) = ![4,8,9,8,5] ∧
    multiplicities (outGrade 1 .Me) = ![4,8,9,8,5] := by decide

theorem input_grade (b : ℕ) : ∑ j, inGrade b j = 35*b+35 := by
  unfold inGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((inputIndex j).val 0).val) = 35 from congrFun inputExponentSums 0,
    show (∑ j, ((inputIndex j).val 2).val) = 35 from congrFun inputExponentSums 2]

theorem output_grade (b : ℕ) (m : Model) :
    ∑ j, outGrade b m j = exponents m 0*b+exponents m 2 := by
  unfold outGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((literalRows m j).2.val 0).val) = _ from congrFun (rowExponentSums m) 0,
    show (∑ j, ((literalRows m j).2.val 2).val) = _ from congrFun (rowExponentSums m) 2]

theorem parab_grade (h h' : Fin 4 → Fin 6 → ℝ) (ha : ∀ i, h i 0 = h' i 0)
    (hb : ∀ i, h i 1 = 0) (hb' : ∀ i, h' i 1 = 0) (hc : ∀ i, h i 2 = h' i 2)
    (hd : ∀ i, h i 3 = 0) (hd' : ∀ i, h' i 3 = 0) (he : ∀ i, h i 4 = h' i 4) :
    (minorMatrix .Pa h).det = (minorMatrix .Pa h').det := by
  refine det_top _ _ (inGrade 0) (outGrade 0 .Pa) ?_ ?_
  · rw [input_grade,output_grade]; rfl
  intro i j
  let t := (literalRows .Pa i).1
  exact Agree.affine (h t) (h' t) (hd t) (hd' t) (he t)
    (Agree.parab _ _ (hb t) (hb' t) (ha t) (hc t)) (literalRows .Pa i).2 (inputEquiv j)

theorem mixed_grade (h h' : Fin 4 → Fin 6 → ℝ) (hb : ∀ i, h i 1 = h' i 1)
    (hd : ∀ i, h i 3 = 0) (hd' : ∀ i, h' i 3 = 0) (he : ∀ i, h i 4 = h' i 4) :
    (minorMatrix .Me h).det = (minorMatrix .Me h').det := by
  refine det_top _ _ (inGrade 1) (outGrade 1 .Me) ?_ ?_
  · rw [input_grade,output_grade]; rfl
  intro i j
  let t := (literalRows .Me i).1
  exact Agree.affine (h t) (h' t) (hd t) (hd' t) (he t)
    (Agree.mixed _ _ (hb t)) (literalRows .Me i).2 (inputEquiv j)

#print axioms parab_blocks
#print axioms mixed_blocks
#print axioms input_grade
#print axioms output_grade
#print axioms parab_grade
#print axioms mixed_grade
end PaperII.AChart
