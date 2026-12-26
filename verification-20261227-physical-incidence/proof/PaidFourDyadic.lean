import LowMargins

/-! II5156–5165. Signed dyadic levels permit subunit scales. For the
quartic regular sum reverse the occupied levels from their maximum.
A decaying tail is obtained by negating the levels. -/

noncomputable section
open PaperI Finset
namespace PaperII.LowDegrees

def shell (i : ℤ) : ℝ := (2 : ℝ)^i

theorem shell_pos (i : ℤ) : 0 < shell i := zpow_pos (by norm_num) i

theorem paid_increasing (s : Finset ℤ) (u U : ℝ) (hu : 0 < u) (hU : 0 < U)
    (ht : ∀ i ∈ s, shell i ≤ U) :
    (∑ i ∈ s, shell i ^ u) ≤ dyadicSummationConstant u * U^u := by
  have hC := dyadicSummationConstant_pos u hu
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    let n : ℤ → ℕ := fun i => (m-i).toNat
    have hm (i) (hi : i ∈ s) : i ≤ m := le_max' s i hi
    have hn (i) (hi : i ∈ s) : (n i : ℤ) = m - i :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm i hi))
    have hni : Set.InjOn n (↑s : Set ℤ) := by
      intro i hi j hj h
      have ha := hn i hi
      have hb := hn j hj
      omega
    have hfactor (i) (hi : i ∈ s) : shell i = dyadicLength (n i) * shell m := by
      rw [dyadicLength, one_div, inv_pow, ← zpow_natCast, hn i hi,
        ← zpow_neg, shell, shell, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      congr 1
      ring
    have hl : (∑ j ∈ s.image n, dyadicLength j ^ u) ≤ dyadicSummationConstant u := by
      have h0 : 0 ≤ (1/2:ℝ)^u := by positivity
      have h1 : (1/2:ℝ)^u < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hu
      simp_rw [dyadicLength_rpow]
      exact ((summable_geometric_of_lt_one h0 h1).sum_le_tsum (s.image n)
        (fun i _ => pow_nonneg h0 i)).trans_eq (tsum_geometric_of_lt_one h0 h1)
    calc
      _ = (∑ j ∈ s.image n, dyadicLength j ^ u) * shell m ^ u := by
        rw [sum_image hni, sum_mul]
        exact sum_congr rfl fun i hi => by
          rw [hfactor i hi, Real.mul_rpow (dyadicLength_pos _).le (shell_pos _).le]
      _ ≤ _ := mul_le_mul hl
        (Real.rpow_le_rpow (shell_pos _).le (ht m (max'_mem s hs)) hu.le)
        (Real.rpow_nonneg (shell_pos _).le _) hC.le
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact mul_nonneg hC.le (Real.rpow_nonneg hU.le _)

theorem paid_decreasing (s : Finset ℤ) (u L : ℝ) (hu : 0 < u) (hL : 0 < L)
    (ht : ∀ i ∈ s, L ≤ shell i) :
    (∑ i ∈ s, shell i ^ (-u)) ≤ dyadicSummationConstant u * L^(-u) := by
  have hneg (i : ℤ) : shell (-i) = (shell i)⁻¹ := zpow_neg _ _
  have hh : ∀ i ∈ s.image Neg.neg, shell i ≤ L⁻¹ := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [hneg]
    simpa only [one_div] using one_div_le_one_div_of_le hL (ht j hj)
  have hb := paid_increasing _ _ _ hu (inv_pos.mpr hL) hh
  rw [sum_image (show Set.InjOn Neg.neg (↑s : Set ℤ) from neg_injective.injOn),
    Real.inv_rpow hL.le, ← Real.rpow_neg hL.le] at hb
  refine le_trans (le_of_eq ?_) hb
  exact sum_congr rfl fun i _ => by
    rw [hneg, Real.inv_rpow (shell_pos i).le, Real.rpow_neg (shell_pos i).le]

#print axioms paid_increasing
#print axioms paid_decreasing
end PaperII.LowDegrees
