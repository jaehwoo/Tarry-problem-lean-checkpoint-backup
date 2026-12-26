import PaidFourDyadic

/-! II2397–2401 and II2853. Compute directly from the two index sets.
The amplitude h has weight one on pure longitudinal rows and two on
rows involving a transverse derivative. Put h = 1 for the Gauss case. -/
noncomputable section
open Finset
namespace PaperII.Quartic

def weightedRows := (range 9 ×ˢ range 5).filter (fun z => 0 < z.1+2*z.2 ∧ z.1+2*z.2 ≤ 8)
def gridRows := (range 5 ×ˢ range 5).erase (0,0)

def amp (z : ℕ × ℕ) := if z.2 = 0 then 1 else (2:ℕ)
def long (z : ℕ × ℕ) := if z.2 = 0 then z.1 - 1 else z.1
def transv (z : ℕ × ℕ) := z.2 - 1

theorem weighted_widths : weightedRows.card = 24 ∧
    (∑ z ∈ weightedRows, amp z) = 40 ∧ (∑ z ∈ weightedRows, long z) = 62 ∧
    (∑ z ∈ weightedRows, transv z) = 14 := by decide

theorem grid_widths : gridRows.card = 24 ∧
    (∑ z ∈ gridRows, amp z) = 44 ∧ (∑ z ∈ gridRows, long z) = 46 ∧
    (∑ z ∈ gridRows, transv z) = 30 := by decide

def widthProduct (R : Finset (ℕ × ℕ)) (h L W : ℝ) :=
  ∏ z ∈ R, h ^ amp z / ((h * L) ^ long z * W ^ transv z)

theorem width_products (h L W : ℝ) :
    widthProduct weightedRows h L W = h^40 / ((h*L)^62 * W^14) ∧
    widthProduct gridRows h L W = h^44 / ((h*L)^46 * W^30) := by
  obtain ⟨_,ha,hl,ht⟩ := weighted_widths
  obtain ⟨_,ha',hl',ht'⟩ := grid_widths
  constructor
  · rw [widthProduct,prod_div_distrib,prod_mul_distrib,
      prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,ha,hl,ht]
  · rw [widthProduct,prod_div_distrib,prod_mul_distrib,
      prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,ha',hl',ht']

#print axioms weighted_widths
#print axioms grid_widths
#print axioms width_products
end PaperII.Quartic
