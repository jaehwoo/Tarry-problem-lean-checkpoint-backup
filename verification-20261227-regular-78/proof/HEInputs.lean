import PaperILean.SamplingScalingStage
import PaperILean.IndexCombinatorics

/-! II1455, II1468–1473. The three hexadecimal digits at position j
(starting on the right) give the input exponents in the order x,y,z.
The order, admissibility and bijection with MonomialIndex are checked here. -/
namespace PaperII.Finite78
open PaperI

def size78 (k : ℕ) : ℕ := if k = 7 then 119 else if k = 8 then 164 else 0

def inputDigits : ℕ → ℕ
  | 7 => 0x700610601520511502430421412403340331322313304250241232223214205160151142133124115106070061052043034025016007600510501420411402330321312303240231222213204150141132123114105060051042033024015006500410401320311302230221212203140131122113104050041032023014005400310301220211202130121112103040031022013004300210201120111102030021012003200110101020011002100010001
  | 8 => 0x800710701620611602530521512503440431422413404350341332323314305260251242233224215206170161152143134125116107080071062053044035026017008700610601520511502430421412403340331322313304250241232223214205160151142133124115106070061052043034025016007600510501420411402330321312303240231222213204150141132123114105060051042033024015006500410401320311302230221212203140131122113104050041032023014005400310301220211202130121112103040031022013004300210201120111102030021012003200110101020011002100010001
  | _ => 0

def rawInput (k j : ℕ) : ℕ × ℕ × ℕ :=
  let e := inputDigits k >>> (12*j)
  ((e >>> 8) % 16, (e >>> 4) % 16, e % 16)

theorem size78_cases (k : ℕ) (j : Fin (size78 k)) : k = 7 ∨ k = 8 := by
  by_contra h
  have : size78 k = 0 := by
    simp only [size78,if_neg (fun a => h (Or.inl a)),if_neg (fun a => h (Or.inr a))]
  exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt) this

private theorem coord_bound (k : ℕ) (j : Fin (size78 k)) :
    let v := rawInput k j.val
    v.1 < k+1 ∧ v.2.1 < k+1 ∧ v.2.2 < k+1 := by
  rcases size78_cases k j with rfl | rfl <;> revert j <;> decide +kernel

def boundedInput (k : ℕ) (j : Fin (size78 k)) : BoundedExponent k :=
  ![⟨(rawInput k j.val).1, (coord_bound k j).1⟩,
    ⟨(rawInput k j.val).2.1, (coord_bound k j).2.1⟩,
    ⟨(rawInput k j.val).2.2, (coord_bound k j).2.2⟩]

private theorem degree_range (k : ℕ) (j : Fin (size78 k)) :
    1 ≤ totalDegree (boundedInput k j) ∧ totalDegree (boundedInput k j) ≤ k := by
  rcases size78_cases k j with rfl | rfl <;> revert j <;> decide +kernel

def inputIndex (k : ℕ) (j : Fin (size78 k)) : MonomialIndex k :=
  ⟨boundedInput k j, degree_range k j⟩

theorem rawInput_eq (k : ℕ) (j : Fin (size78 k)) :
    rawInput k j.val = (((inputIndex k j).val 0).val, ((inputIndex k j).val 1).val,
      ((inputIndex k j).val 2).val) := by rfl

theorem size78_dimension (k : ℕ) (hk : k = 7 ∨ k = 8) : size78 k = dimension k := by
  rcases hk with rfl | rfl <;> decide +kernel

theorem input_order (k : ℕ) (i : Fin (size78 k)) (hi : i.val+1 < size78 k) :
    let a := (inputIndex k i).val
    let b := (inputIndex k ⟨i.val+1,hi⟩).val
    totalDegree a < totalDegree b ∨
      totalDegree a = totalDegree b ∧ (a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1) := by
  rcases size78_cases k i with rfl | rfl <;> revert hi i <;> decide +kernel

theorem inputIndex_bijective (k : ℕ) (hk : k = 7 ∨ k = 8) :
    Function.Bijective (inputIndex k) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · have hr : Function.Injective (fun j : Fin (size78 k) => rawInput k j.val) := by
      rcases hk with rfl | rfl <;> unfold Function.Injective <;> decide +kernel
    intro i j hij
    apply hr
    dsimp only
    rw [rawInput_eq k i, rawInput_eq k j, hij]
  · rw [Fintype.card_fin,card_monomialIndex]
    exact size78_dimension k hk

noncomputable def inputEquiv (k : ℕ) (hk : k = 7 ∨ k = 8) :
    Fin (size78 k) ≃ MonomialIndex k :=
  Equiv.ofBijective (inputIndex k) (inputIndex_bijective k hk)

@[simp] theorem inputEquiv_apply (k : ℕ) (hk : k = 7 ∨ k = 8) (j : Fin (size78 k)) :
    inputEquiv k hk j = inputIndex k j := rfl

theorem inputExponentSums (k : ℕ) (hk : k = 7 ∨ k = 8) :
    (fun a : Fin 3 => ∑ j, ((inputIndex k j).val a).val) = fun _ => chi k := by
  rcases hk with rfl | rfl <;> decide +kernel

#print axioms size78_cases
#print axioms coord_bound
#print axioms degree_range
#print axioms rawInput_eq
#print axioms size78_dimension
#print axioms input_order
#print axioms inputIndex_bijective
#print axioms inputEquiv_apply
#print axioms inputExponentSums
end PaperII.Finite78
