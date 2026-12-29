import HXRows
import HNObstruction

/-! II1592 onward. For case 20, test the proposed homogeneous extension
of the fixed degree-ten rows at the two admissible vertices. -/
namespace PaperII.Finite11
open PaperI
open Finite9 (ExtensionRow)
open Finite78 (samples costs region enlarged window exponent)
open Finset

def HomogeneousEleven (S : Finset ExtensionRow) : Prop :=
  ∀ p ∈ S, p.2.1 + p.2.2.1 + p.2.2.2 = 11

/-- For fixed x+y the sample and x determine both y and z. -/
theorem case20_slice_card {S : Finset ExtensionRow} (h : HomogeneousEleven S) (j : ℕ) :
    (S.filter fun p => p.2.1 + p.2.2.1 = j).card ≤ 3 * (j+1) := by
  let A := S.filter fun p => p.2.1 + p.2.2.1 = j
  let f : A → Fin 3 × Fin (j+1) := fun p =>
    (p.val.1, ⟨p.val.2.1, by
      obtain ⟨_, hs⟩ := mem_filter.mp p.property
      omega⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨t,x,y,z⟩,ha⟩ ⟨⟨t',x',y',z'⟩,hb⟩ he
    have ht : t = t' := congrArg Prod.fst he
    have hx : x = x' := congrArg (fun u => u.2.val) he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hb
    have hd : x+y+z = 11 := h _ h₁
    have hd' : x'+y'+z' = 11 := h _ h₃
    change x+y = j at h₂
    change x'+y' = j at h₄
    have hy : y = y' := by omega
    have hz : z = z' := by omega
    apply Subtype.ext
    exact Prod.ext ht (Prod.ext hx (Prod.ext hy hz))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- The 63 possible rows of cost below six save at most 168 in total. -/
theorem case20_homogeneous_cost {S : Finset ExtensionRow}
    (h : HomogeneousEleven S) (hn : S.card = 78) :
    300 ≤ ∑ p ∈ S, (p.2.1 + p.2.2.1) := by
  have h₀ := case20_slice_card h 0
  have h₁ := case20_slice_card h 1
  have h₂ := case20_slice_card h 2
  have h₃ := case20_slice_card h 3
  have h₄ := case20_slice_card h 4
  have h₅ := case20_slice_card h 5
  have hs : (∑ _p ∈ S, (6 : ℕ)) ≤ ∑ p ∈ S,
      (p.2.1 + p.2.2.1 + (if p.2.1 + p.2.2.1 = 0 then 6 else 0) +
        (if p.2.1 + p.2.2.1 = 1 then 5 else 0) +
        (if p.2.1 + p.2.2.1 = 2 then 4 else 0) +
        (if p.2.1 + p.2.2.1 = 3 then 3 else 0) +
        (if p.2.1 + p.2.2.1 = 4 then 2 else 0) +
        (if p.2.1 + p.2.2.1 = 5 then 1 else 0)) := by
    apply sum_le_sum
    intro p _
    generalize p.2.1 + p.2.2.1 = a
    by_cases ha : a ≤ 5
    · interval_cases a <;> decide
    · have hb : 6 ≤ a := by omega
      apply hb.trans
      omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
    ← sum_filter, ← sum_filter, ← sum_filter] at hs
  simp only [sum_const,smul_eq_mul,hn] at hs
  omega

/-- For fixed x, the pair (time,y) determines z by homogeneity. -/
theorem case20_x_card {S : Finset ExtensionRow} (h : HomogeneousEleven S) (j : ℕ) :
    (S.filter fun p => p.2.1 = j).card ≤ 3 * (12-j) := by
  let A := S.filter fun p => p.2.1 = j
  let f : A → Fin 3 × Fin (12-j) := fun p =>
    (p.val.1, ⟨p.val.2.2.1, by
      obtain ⟨hs, hx⟩ := mem_filter.mp p.property
      have := h _ hs
      omega⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨t,x,y,z⟩,ha⟩ ⟨⟨t',x',y',z'⟩,hb⟩ he
    have ht : t = t' := congrArg Prod.fst he
    have hy : y = y' := congrArg (fun u => u.2.val) he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hb
    have hd : x+y+z = 11 := h _ h₁
    have hd' : x'+y'+z' = 11 := h _ h₃
    change x = j at h₂
    change x' = j at h₄
    apply Subtype.ext
    exact Prod.ext ht (Prod.ext (h₂.trans h₄.symm) (Prod.ext hy (by
      change z = z'
      omega)))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- At most 36 rows have x = 0 and at most 33 have x = 1.
Every remaining row costs at least thirteen. -/
theorem case20_other_cost {S : Finset ExtensionRow}
    (h : HomogeneousEleven S) (hn : S.card = 78) :
    909 ≤ ∑ p ∈ S, (2*p.2.1 + p.2.2.1 + p.2.2.2) := by
  have h₀ : (S.filter fun p => p.2.1 = 0).card ≤ 36 := case20_x_card h 0
  have h₁ : (S.filter fun p => p.2.1 = 1).card ≤ 33 := case20_x_card h 1
  have hs : (∑ _p ∈ S, (13 : ℕ)) ≤ ∑ p ∈ S,
      (2*p.2.1 + p.2.2.1 + p.2.2.2 + (if p.2.1 = 0 then 2 else 0) +
        (if p.2.1 = 1 then 1 else 0)) := by
    apply sum_le_sum
    intro p hp
    have := h p hp
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at hs
  simp only [sum_const,smul_eq_mul,hn] at hs
  omega

/-- Coordinate sums of the degree-ten case-20 rows and the 78 proposed new rows. -/
def case20Appended (S : Finset ExtensionRow) : Fin 3 → ℕ :=
  (fun a : Fin 3 => ∑ j, (((Finite10.fullRows 20 j).2).val a).val) +
    ![∑ p ∈ S, p.2.1, ∑ p ∈ S, p.2.2.1, ∑ p ∈ S, p.2.2.2]

/-- At the minimizing vertex (0,1,0) the homogeneous extension falls below
the target 1139 even before imposing the determinant condition. -/
theorem case20_extension_ceiling {S : Finset ExtensionRow}
    (h : HomogeneousEleven S) (hn : S.card = 78) :
    region 20 0 1 0 ∧
    exponent 11 (samples 20) (case20Appended S) (costs 20 0 1 0) ≤ 1104 ∧
    (1104 : ℝ) < 1139 := by
  refine ⟨by norm_num [region,enlarged,window], ?_, by norm_num⟩
  have hw := case20_homogeneous_cost h hn
  rw [sum_add_distrib] at hw
  have hw' : (300 : ℝ) ≤ (↑(∑ p ∈ S, p.2.1) : ℝ) + ↑(∑ p ∈ S, p.2.2.1) := by
    exact_mod_cast hw
  rw [case20Appended, Finite10.rowExponentSums 20 (by decide),
    show Finite10.sums 20 = ![253,339,1092] by rfl]
  have last (x y z : ℕ) : ![x,y,z] (2 : Fin 3) = z := rfl
  norm_num [exponent,samples,costs,show chi 11 = 1001 by decide,last,Nat.cast_sum] at hw' ⊢
  linarith only [hw']

/-- At the previous test vertex (1,0,1), the ceiling falls below the
supplied degree-eleven value 1267. -/
theorem case20_extension_other {S : Finset ExtensionRow}
    (h : HomogeneousEleven S) (hn : S.card = 78) :
    region 20 1 0 1 ∧
    exponent 11 (samples 20) (case20Appended S) (costs 20 1 0 1) ≤ 1146 ∧
    (1146 : ℝ) < 1267 := by
  refine ⟨by norm_num [region,enlarged,window], ?_, by norm_num⟩
  have hw := case20_other_cost h hn
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hw
  have hw' : (909 : ℝ) ≤ 2 * (↑(∑ p ∈ S, p.2.1) : ℝ) +
      ↑(∑ p ∈ S, p.2.2.1) + ↑(∑ p ∈ S, p.2.2.2) := by
    exact_mod_cast hw
  rw [case20Appended, Finite10.rowExponentSums 20 (by decide), show Finite10.sums 20 = ![253,339,1092] by rfl]
  have last (x y z : ℕ) : ![x,y,z] (2 : Fin 3) = z := rfl
  norm_num [exponent,samples,costs,show chi 11 = 1001 by decide,last,Nat.cast_sum] at hw' ⊢
  linarith only [hw']

#print axioms case20_slice_card
#print axioms case20_homogeneous_cost
#print axioms case20_x_card
#print axioms case20_other_cost
#print axioms case20_extension_ceiling
#print axioms case20_extension_other
end PaperII.Finite11
