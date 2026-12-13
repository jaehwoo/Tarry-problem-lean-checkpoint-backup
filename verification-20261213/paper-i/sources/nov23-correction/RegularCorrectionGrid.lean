import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

namespace PaperI.RegularCorrection

open Set

private theorem floor_code {K : ℕ} {x : ℝ} (hx : |x| ≤ K) :
    ∃ z : Fin (2 * K + 1), (z.val : ℤ) - K = ⌊x⌋ := by
  have hl : -(K : ℤ) ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    simpa using (abs_le.mp hx).1
  have hu : ⌊x⌋ ≤ (K : ℤ) := by
    have h : (⌊x⌋ : ℝ) ≤ (K : ℝ) := (Int.floor_le x).trans (abs_le.mp hx).2
    exact_mod_cast h
  let n := (⌊x⌋ + (K : ℤ)).toNat
  have hn : (n : ℤ) = ⌊x⌋ + K := Int.toNat_of_nonneg (by omega)
  exact ⟨⟨n, by omega⟩, by change (n : ℤ) - K = ⌊x⌋; omega⟩

/-- One lattice works for the entire output window. The index type has
`(2*K+1)^s` elements and is independent of the label and physical frame. -/
theorem exists_fixed_lattice (s K : ℕ) (M δ : ℝ) (hδ : 0 < δ)
    (hK : M ≤ K * δ) :
    ∃ q : (Fin s → Fin (2 * K + 1)) → (Fin s → ℝ),
      Fintype.card (Fin s → Fin (2 * K + 1)) = (2 * K + 1) ^ s ∧
      ∀ x : Fin s → ℝ, (∀ i, |x i| ≤ M) →
        ∃ j, ∀ i, 0 ≤ x i - q j i ∧ x i - q j i < δ := by
  classical
  let q : (Fin s → Fin (2 * K + 1)) → (Fin s → ℝ) :=
    fun j i => ((j i).val - (K : ℝ)) * δ
  refine ⟨q, by simp [Fintype.card_fun], ?_⟩
  intro x hx
  have hbound (i : Fin s) : |x i / δ| ≤ K := by
    rw [abs_div, abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr ((hx i).trans hK)
  choose j hj using fun i => floor_code (hbound i)
  refine ⟨j, fun i => ?_⟩
  have hc : ((j i).val : ℝ) - K = (⌊x i / δ⌋ : ℝ) := by
    exact_mod_cast hj i
  have hlo := Int.floor_le (x i / δ)
  have hhi := Int.lt_floor_add_one (x i / δ)
  have hlo' := (le_div_iff₀ hδ).mp hlo
  have hhi' := (div_lt_iff₀ hδ).mp hhi
  dsimp [q]
  rw [hc]
  constructor
  · linarith
  · rw [add_mul, one_mul] at hhi'
    linarith

/-- A strict Euclidean target radius follows from the coordinatewise grid. -/
theorem exists_fixed_euclidean_lattice (s K : ℕ) (M δ τ : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) (hK : M ≤ K * δ)
    (hmesh : s * δ ^ 2 < τ ^ 2) :
    ∃ q : (Fin s → Fin (2 * K + 1)) → EuclideanSpace ℝ (Fin s),
      Fintype.card (Fin s → Fin (2 * K + 1)) = (2 * K + 1) ^ s ∧
      ∀ x : EuclideanSpace ℝ (Fin s), (∀ i, |x i| ≤ M) →
        ∃ j, dist x (q j) < τ := by
  obtain ⟨q, hcard, hq⟩ := exists_fixed_lattice s K M δ hδ hK
  let toEuclidean := (WithLp.equiv 2 (Fin s → ℝ)).symm
  refine ⟨fun j => toEuclidean (q j), hcard, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := hq (fun i => x i) hx
  refine ⟨j, ?_⟩
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ i : Fin s, dist (x i) (toEuclidean (q j) i) ^ 2) ≤ s * δ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin s, δ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        change |x i - q j i| ^ 2 ≤ δ ^ 2
        rw [abs_of_nonneg (hj i).1]
        nlinarith only [(hj i).1, (hj i).2, hδ,
          mul_nonneg (sub_nonneg.mpr (hj i).2.le) (show 0 ≤ δ + (x i - q j i) by linarith [(hj i).1])]
      _ = _ := by simp
  exact Real.sqrt_lt' hτ |>.mpr (hsum.trans_lt hmesh)

/-- The integer extent uses at most one extra mesh in each direction. -/
theorem exists_lattice_extent (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ K : ℕ, M ≤ K * δ ∧ (K : ℝ) < M / δ + 1 := by
  refine ⟨⌈M / δ⌉₊, ?_, ?_⟩
  · exact (div_le_iff₀ hδ).mp (Nat.le_ceil (M / δ))
  · exact Nat.ceil_lt_add_one (div_nonneg hM hδ.le)

#print axioms exists_fixed_lattice
#print axioms exists_fixed_euclidean_lattice
#print axioms exists_lattice_extent

end PaperI.RegularCorrection
