import HLRowBasis
import HLScaleData

/-! II1592–1632. Total exponents and matching grade multiplicities of the
complete 363 rows and columns. The grade computation uses the coefficient
indices themselves, with their original time indices. -/
namespace PaperII.Finite11
open PaperI
open PaperII.Finite78 (samples requiredGrade)

theorem inputExponentSums :
    (fun a : Fin 3 => ∑ j, ((fullInput j).val a).val) = fun _ => chi 11 := by
  decide +kernel

def multiplicity (i : ℕ) (f : Full → MonomialIndex 11) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun j => requiredGrade i (f j) = d).card

private def rowTotal (b : Fin 22) : Prop :=
  (fun a : Fin 3 => ∑ j, (((fullRows (b.val+1) j).2).val a).val) = sums (b.val+1)

private def sameGrades (b : Fin 22) : Prop :=
  ∀ d : Fin 12, multiplicity (b.val+1) (fun j => (fullRows (b.val+1) j).2) d.val =
      multiplicity (b.val+1) fullInput d.val

private theorem checkedRow0 : rowTotal 0 ∧ sameGrades 0 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow0

private theorem checkedRow1 : rowTotal 1 ∧ sameGrades 1 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow1

private theorem checkedRow2 : rowTotal 2 ∧ sameGrades 2 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow2

private theorem checkedRow3 : rowTotal 3 ∧ sameGrades 3 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow3

private theorem checkedRow4 : rowTotal 4 ∧ sameGrades 4 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow4

private theorem checkedRow5 : rowTotal 5 ∧ sameGrades 5 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow5

private theorem checkedRow6 : rowTotal 6 ∧ sameGrades 6 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow6

private theorem checkedRow7 : rowTotal 7 ∧ sameGrades 7 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow7

private theorem checkedRow8 : rowTotal 8 ∧ sameGrades 8 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow8

private theorem checkedRow9 : rowTotal 9 ∧ sameGrades 9 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow9

private theorem checkedRow10 : rowTotal 10 ∧ sameGrades 10 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow10

private theorem checkedRow11 : rowTotal 11 ∧ sameGrades 11 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow11

private theorem checkedRow12 : rowTotal 12 ∧ sameGrades 12 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow12

private theorem checkedRow13 : rowTotal 13 ∧ sameGrades 13 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow13

private theorem checkedRow14 : rowTotal 14 ∧ sameGrades 14 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow14

private theorem checkedRow15 : rowTotal 15 ∧ sameGrades 15 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow15

private theorem checkedRow16 : rowTotal 16 ∧ sameGrades 16 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow16

private theorem checkedRow17 : rowTotal 17 ∧ sameGrades 17 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow17

private theorem checkedRow18 : rowTotal 18 ∧ sameGrades 18 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow18

private theorem checkedRow19 : rowTotal 19 ∧ sameGrades 19 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow19

private theorem checkedRow20 : rowTotal 20 ∧ sameGrades 20 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow20

private theorem checkedRow21 : rowTotal 21 ∧ sameGrades 21 := by
  unfold rowTotal sameGrades
  decide +kernel
#print axioms checkedRow21

private theorem rowChecks (b : Fin 22) : rowTotal b ∧ sameGrades b := by
  fin_cases b
  · exact checkedRow0
  · exact checkedRow1
  · exact checkedRow2
  · exact checkedRow3
  · exact checkedRow4
  · exact checkedRow5
  · exact checkedRow6
  · exact checkedRow7
  · exact checkedRow8
  · exact checkedRow9
  · exact checkedRow10
  · exact checkedRow11
  · exact checkedRow12
  · exact checkedRow13
  · exact checkedRow14
  · exact checkedRow15
  · exact checkedRow16
  · exact checkedRow17
  · exact checkedRow18
  · exact checkedRow19
  · exact checkedRow20
  · exact checkedRow21

#print axioms rowChecks

theorem rowExponentSums (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    (fun a : Fin 3 => ∑ j, (((fullRows i j).2).val a).val) = sums i := by
  have h : ∀ b : Fin 22,
      (fun a : Fin 3 => ∑ j, (((fullRows (b.val+1) j).2).val a).val) =
      sums (b.val+1) := fun b => (rowChecks b).1
  have ha := h ⟨i-1, by omega⟩
  dsimp only at ha
  rw [Nat.sub_add_cancel hi.1] at ha
  exact ha

private theorem finite_multiplicities :
    ∀ a : Fin 22, ∀ d : Fin 12,
      multiplicity (a.val+1) (fun j => (fullRows (a.val+1) j).2) d.val =
      multiplicity (a.val+1) fullInput d.val := fun a => (rowChecks a).2

theorem grading_multiplicities (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) (d : ℕ) :
    multiplicity i (fun j => (fullRows i j).2) d = multiplicity i fullInput d := by
  by_cases hd : d ≤ 11
  · have ha := finite_multiplicities ⟨i-1, by omega⟩ ⟨d,by omega⟩
    dsimp only at ha
    rw [Nat.sub_add_cancel hi.1] at ha
    exact ha
  · have hz (f : Full → MonomialIndex 11) : multiplicity i f d = 0 := by
      have hn (j : Full) : requiredGrade i (f j) ≠ d :=
        ne_of_lt (lt_of_le_of_lt (Finite78.grade_le _ _) (lt_of_not_ge hd))
      simp [multiplicity,hn]
    rw [hz, hz]

theorem row_certificate (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    Function.Bijective fullInput ∧ Function.Injective (fullRows i) ∧
    (∀ j, (fullRows i j).1 < samples i) ∧
    (∀ t : Fin (samples i), ∃ j, (fullRows i j).1 = t.val) ∧
    ((fun a : Fin 3 => ∑ j, (((fullRows i j).2).val a).val) = sums i) ∧
    (∀ d, multiplicity i (fun j => (fullRows i j).2) d = multiplicity i fullInput d) :=
  ⟨fullInput_bijective,fullRows_injective i hi,full_sample_lt i hi,
    full_sample_used i hi,rowExponentSums i hi,grading_multiplicities i hi⟩

#print axioms inputExponentSums
#print axioms rowExponentSums
#print axioms finite_multiplicities
#print axioms grading_multiplicities
#print axioms row_certificate
end PaperII.Finite11
