import HNRowBasis
import HNScaleData

/-! II1578–1590. Total exponents and matching grade multiplicities of the
complete 219 rows and columns. The grade computation uses the coefficient
indices themselves, including the embedded degree-eight part. -/
namespace PaperII.Finite9
open PaperI
open PaperII.Finite78 (samples requiredGrade)

theorem inputExponentSums :
    (fun a : Fin 3 => ∑ j, ((fullInput j).val a).val) = fun _ => chi 9 := by
  decide +kernel

theorem rowExponentSums (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    (fun a : Fin 3 => ∑ j, (((fullRows i j).2).val a).val) = sums i := by
  have h : ∀ b : Fin 22,
      (fun a : Fin 3 => ∑ j, (((fullRows (b.val+1) j).2).val a).val) =
      sums (b.val+1) := by decide +kernel
  have ha := h ⟨i-1, by omega⟩
  dsimp only at ha
  rw [Nat.sub_add_cancel hi.1] at ha
  exact ha

def multiplicity (i : ℕ) (f : Full → MonomialIndex 9) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun j => requiredGrade i (f j) = d).card

private theorem finite_multiplicities :
    ∀ a : Fin 22, ∀ d : Fin 10,
      multiplicity (a.val+1) (fun j => (fullRows (a.val+1) j).2) d.val =
      multiplicity (a.val+1) fullInput d.val := by
  decide +kernel

theorem grading_multiplicities (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) (d : ℕ) :
    multiplicity i (fun j => (fullRows i j).2) d = multiplicity i fullInput d := by
  by_cases hd : d ≤ 9
  · have ha := finite_multiplicities ⟨i-1, by omega⟩ ⟨d,by omega⟩
    dsimp only at ha
    rw [Nat.sub_add_cancel hi.1] at ha
    exact ha
  · have hz (f : Full → MonomialIndex 9) : multiplicity i f d = 0 := by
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
end PaperII.Finite9
