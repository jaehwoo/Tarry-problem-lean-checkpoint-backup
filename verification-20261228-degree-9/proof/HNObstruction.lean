import HNRows

/-! II1578–1590 and the subsequent degree-ten estimate.
Only the proposed extension of the fixed case-20 rows by homogeneous
degree-ten outputs is tested here. The supplied degree-ten minor uses
a different row set. -/
namespace PaperII.Finite9
open PaperI
open Finite78 (samples costs region enlarged window exponent)
open Finset

/-- Time, x, y, z for a candidate additional row, with the same three sample times. -/
abbrev ExtensionRow := Fin 3 × ℕ × ℕ × ℕ

def HomogeneousTen (S : Finset ExtensionRow) : Prop :=
  ∀ p ∈ S, p.2.1 + p.2.2.1 + p.2.2.2 = 10

/-- For fixed x, the pair (time,y) determines z by homogeneity. -/
theorem case20_slice_card {S : Finset ExtensionRow} (h : HomogeneousTen S) (j : ℕ) :
    (S.filter fun p => p.2.1 = j).card ≤ 3 * (11-j) := by
  let A := S.filter fun p => p.2.1 = j
  let f : A → Fin 3 × Fin (11-j) := fun p =>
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
    have hd : x+y+z = 10 := h _ h₁
    have hd' : x'+y'+z' = 10 := h _ h₃
    change x = j at h₂
    change x' = j at h₄
    apply Subtype.ext
    exact Prod.ext ht (Prod.ext (h₂.trans h₄.symm) (Prod.ext hy (by
      change z = z'
      omega)))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- At most 33 rows have x = 0 and at most 30 have x = 1.
Every remaining row costs at least twelve. -/
theorem case20_homogeneous_cost {S : Finset ExtensionRow}
    (h : HomogeneousTen S) (hn : S.card = 66) :
    696 ≤ ∑ p ∈ S, (2*p.2.1 + p.2.2.1 + p.2.2.2) := by
  have h₀ : (S.filter fun p => p.2.1 = 0).card ≤ 33 := case20_slice_card h 0
  have h₁ : (S.filter fun p => p.2.1 = 1).card ≤ 30 := case20_slice_card h 1
  have hs : (∑ _p ∈ S, (12 : ℕ)) ≤ ∑ p ∈ S,
      (2*p.2.1 + p.2.2.1 + p.2.2.2 + (if p.2.1 = 0 then 2 else 0) +
        (if p.2.1 = 1 then 1 else 0)) := by
    apply sum_le_sum
    intro p hp
    have := h p hp
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at hs
  simp only [sum_const,smul_eq_mul,hn] at hs
  omega

/-- Exponent sums of the original 219 rows together with the proposed new ones. -/
def case20Appended (S : Finset ExtensionRow) : Fin 3 → ℕ :=
  (fun a : Fin 3 => ∑ j, (((fullRows 20 j).2).val a).val) +
    ![∑ p ∈ S, p.2.1, ∑ p ∈ S, p.2.2.1, ∑ p ∈ S, p.2.2.2]

/-- At the admissible vertex (1,0,1), the scale is (2,1,1) and the net
costs 6 for each of the two extra frames. Even before imposing the
determinant condition the homogeneous extension misses the target. -/
theorem case20_extension_ceiling {S : Finset ExtensionRow}
    (h : HomogeneousTen S) (hn : S.card = 66) :
    region 20 1 0 1 ∧
    exponent 10 (samples 20) (case20Appended S) (costs 20 1 0 1) ≤ 702 ∧
    (702 : ℝ) < 819 := by
  refine ⟨by norm_num [region,enlarged,window], ?_, by norm_num⟩
  have hw := case20_homogeneous_cost h hn
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hw
  have hw' : (696 : ℝ) ≤ 2 * (↑(∑ p ∈ S, p.2.1) : ℝ) +
      ↑(∑ p ∈ S, p.2.2.1) + ↑(∑ p ∈ S, p.2.2.2) := by
    exact_mod_cast hw
  rw [case20Appended, rowExponentSums 20 (by decide), show sums 20 = ![182,251,835] by rfl]
  have last (x y z : ℕ) : ![x,y,z] (2 : Fin 3) = z := rfl
  norm_num [exponent,samples,costs,show chi 10 = 715 by decide,last,Nat.cast_sum] at hw' ⊢
  linarith only [hw']

#print axioms case20_slice_card
#print axioms case20_homogeneous_cost
#print axioms case20_extension_ceiling
end PaperII.Finite9

