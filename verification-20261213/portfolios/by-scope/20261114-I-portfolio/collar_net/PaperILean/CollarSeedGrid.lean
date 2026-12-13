import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

namespace PaperI.CollarNet

open scoped BigOperators

noncomputable section

/-- The raw derivatives retained by a degree-`k` collar seed. The centered
constants `A₀` and `B₀` are fixed and do not index grid choices. -/
abbrev SeedIndex (k : ℕ) := Unit ⊕ Fin (k - 1) ⊕ Fin k ⊕ Fin k ⊕ Unit ⊕ Fin (k + 1)

/-- The families in order are A₁, A₂ through Aₖ, B₁ through Bₖ,
D₁ through Dₖ, D₀, and V₀ through Vₖ. -/
def rawOrder {k : ℕ} : SeedIndex k → ℕ
  | .inl _ => 1
  | .inr (.inl j) => j + 2
  | .inr (.inr (.inl j)) => j + 1
  | .inr (.inr (.inr (.inl j))) => j + 1
  | .inr (.inr (.inr (.inr (.inl _)))) => 0
  | .inr (.inr (.inr (.inr (.inr j)))) => j

def verticalMeshOffset {k : ℕ} : SeedIndex k → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => 0

def meshOrder {k : ℕ} (j : SeedIndex k) : ℕ := rawOrder j + verticalMeshOffset j

/-- The exponent in the radius after a raw seed derivative is divided by
its length-dependent mesh. -/
def rangeOrder {k : ℕ} : SeedIndex k → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr (.inl _)))) => 0
  | .inr (.inr (.inr (.inr (.inr _)))) => 0

def mesh {k : ℕ} (c L : ℝ) (j : SeedIndex k) : ℝ := c / L ^ meshOrder j

def gridRadius {k : ℕ} (M c L : ℝ) (j : SeedIndex k) : ℤ := ⌈(M / c) * L ^ rangeOrder j⌉

def seedGrid (k : ℕ) (M c L : ℝ) : Finset (SeedIndex k → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (-gridRadius M c L j) (gridRadius M c L j)

def rounded {k : ℕ} (c L : ℝ) (z : SeedIndex k → ℤ) (j : SeedIndex k) : ℝ :=
  (z j : ℝ) * mesh c L j

theorem sum_rangeOrder {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : SeedIndex k, rangeOrder j = 5 * k - 1 := by
  simp [Fintype.sum_sum_type, rangeOrder, Finset.sum_const, Nat.mul_comm _ 2]
  omega

theorem card_seedIndex {k : ℕ} (hk : 1 ≤ k) : Fintype.card (SeedIndex k) = 4*k + 2 := by
  simp [Fintype.card_sum]
  omega

private theorem grid_factor {k : ℕ} {M c L : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hL : 1 ≤ L)
    (j : SeedIndex k) :
    ((Finset.Icc (-gridRadius M c L j) (gridRadius M c L j)).card : ℝ) ≤
      (2 * (M / c) + 3) * L ^ rangeOrder j := by
  let q := (M / c) * L ^ rangeOrder j
  let z := gridRadius M c L j
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hz : 0 ≤ z := Int.ceil_nonneg hq
  have hz' : (z : ℝ) ≤ q + 1 := (Int.ceil_lt_add_one q).le
  have hpow : 1 ≤ L ^ rangeOrder j := one_le_pow₀ hL
  have hcard : ((Finset.Icc (-z) z).card : ℝ) = 2 * (z : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ z + 1 - (-z) := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    push_cast
    ring
  change ((Finset.Icc (-z) z).card : ℝ) ≤ _
  rw [hcard]
  dsimp only [q] at hz'
  linarith

/-- Cardinality of the coefficient-independent box on the prescribed meshes. -/
theorem seedGrid_card {k : ℕ} {M c L : ℝ} (hk : 1 ≤ k)
    (hM : 0 ≤ M) (hc : 0 < c) (hL : 1 ≤ L) :
    ((seedGrid k M c L).card : ℝ) ≤ (2 * (M / c) + 3) ^ (4*k+2) * L ^ (5*k-1) := by
  rw [seedGrid, Fintype.card_piFinset]
  push_cast
  refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ =>
    grid_factor hM hc hL j)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_seedIndex hk,
    Finset.prod_pow_eq_pow_sum, sum_rangeOrder hk]

/-- For each endpoint jet the box contains a simultaneous rounding. This input
condition is the prepared raw bound after multiplying it by the mesh denominator.
In particular its entries for `Bⱼ` include the extra factor of `L`. -/
theorem seedGrid_round {k : ℕ} {M c L : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (u : SeedIndex k → ℝ) (hu : ∀ j, |u j| * L ^ meshOrder j ≤ M * L ^ rangeOrder j) :
    ∃ z ∈ seedGrid k M c L, ∀ j, |rounded c L z j - u j| < mesh c L j := by
  let z : SeedIndex k → ℤ := fun j => ⌊u j / mesh c L j⌋
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hm (j : SeedIndex k) : 0 < mesh c L j := by unfold mesh; positivity
  refine ⟨z, ?_, ?_⟩
  · rw [seedGrid, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hb : |u j / mesh c L j| ≤ (M / c) * L ^ rangeOrder j := by
      rw [abs_div, abs_of_pos (hm j), mesh, div_div_eq_mul_div, div_mul_eq_mul_div]
      exact (div_le_div_iff_of_pos_right hc).2 (hu j)
    obtain ⟨hlow, hhigh⟩ := abs_le.mp hb
    change -gridRadius M c L j ≤ ⌊u j / mesh c L j⌋ ∧
      ⌊u j / mesh c L j⌋ ≤ gridRadius M c L j
    constructor
    · apply Int.le_floor.mpr
      rw [Int.cast_neg]
      exact (neg_le_neg (Int.le_ceil _)).trans hlow
    · exact (Int.floor_le_floor hhigh).trans (Int.floor_le_ceil _)
  · intro j
    rw [abs_sub_comm]
    have hnonneg := Int.sub_floor_div_mul_nonneg (u j) (hm j)
    simpa [rounded, z, abs_of_nonneg hnonneg] using Int.sub_floor_div_mul_lt (u j) (hm j)

end
end PaperI.CollarNet
