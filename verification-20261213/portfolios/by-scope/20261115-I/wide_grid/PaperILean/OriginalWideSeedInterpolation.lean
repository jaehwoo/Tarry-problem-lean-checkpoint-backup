import PaperILean.OriginalWideSeedGrid
import PaperILean.OriginalWideSeedWidths
import PaperILean.CollarTaylorSeed

namespace PaperI.WideRibbon

open PaperI.CollarNet
noncomputable section

private theorem derivativeOrder_surjOn {k n : ℕ} (hn : 0 < n) (hnk : n ≤ k) :
    ∃ j : SeedOrder k, derivativeOrder j = n := by
  by_cases h : n = 1
  · exact ⟨.inl (), h.symm⟩
  · let i : Fin (k-1) := ⟨n-2, by omega⟩
    exact ⟨.inr i, show n-2+2=n by omega⟩

/-- For the fixed rounded jet, interpolate the actual error in centered normalized
coordinates. Errors are raw derivatives. The interpolation parameter changes
every derivative by at most the original rounding budget on the whole unit interval. -/
theorem seedGrid_interpolate {k N : ℕ} {M c w H : ℝ} (hk : 1 ≤ k)
    (hc : 0 < c) (hw : 0 < w) (hH : 1 ≤ H)
    (u : SeedOrder k → ℝ) (hu : ∀ j, |u j| * H ^ derivativeOrder j ≤ M * w * H ^ countOrder j) :
    ∃ a ∈ seedGrid k M c H, ∃ e : ℝ → ℝ,
      e 0 = 0 ∧ ContDiff ℝ N e ∧
      (∀ j, iteratedDeriv (derivativeOrder j) e 0 =
        (rounded c w H a j - u j) * H ^ derivativeOrder j / w) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ContDiffAt ℝ N (fun s => t * e s) 0 ∧ JetLE N (fun s => t * e s) 0 c := by
  classical
  obtain ⟨a,ha,he⟩ := seedGrid_round hc hw hH u hu
  let coeff (n : ℕ) : ℝ :=
    if h : ∃ j : SeedOrder k, derivativeOrder j = n then
      (rounded c w H a h.choose - u h.choose) * H^n / w
    else 0
  have hi : Function.Injective (derivativeOrder (k:=k)) := by
    intro j l h
    rcases j with j | j <;> rcases l with l | l
    · rfl
    · simp [derivativeOrder] at h
    · simp [derivativeOrder] at h
    · have hv : j.val = l.val := by simpa [derivativeOrder] using h
      congr 1
      exact Fin.ext hv
  have hpos (j : SeedOrder k) : 0 < derivativeOrder j := by cases j <;> simp [derivativeOrder]
  have hle (j : SeedOrder k) : derivativeOrder j ≤ k := by
    cases j with
    | inl _ => exact hk
    | inr j =>
      have := j.isLt
      simp only [derivativeOrder]
      omega
  let e := taylor k coeff
  have hz : coeff 0 = 0 := by
    unfold coeff
    rw [dif_neg]
    rintro ⟨j,hj⟩
    exact (Nat.ne_of_gt (hpos j)) hj
  refine ⟨a,ha,e,(taylor_center _ _).trans hz,taylor_smooth _ _ _,?_,?_⟩
  · intro j
    rw [taylor_raw, if_pos (hle j)]
    unfold coeff
    have hex : ∃ l : SeedOrder k, derivativeOrder l = derivativeOrder j := ⟨j,rfl⟩
    rw [dif_pos hex, hi hex.choose_spec]
  · intro t ht ht₁
    have hsmooth : ContDiffAt ℝ N e 0 := (taylor_smooth k coeff _).contDiffAt
    refine ⟨contDiffAt_const.mul hsmooth,?_⟩
    intro n hn
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_const_mul (hsmooth.of_le (coe_order_le hn)), taylor_raw,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    by_cases hnk : n ≤ k
    swap
    · simpa only [if_neg hnk, abs_zero, mul_zero] using hc.le
    rw [if_pos hnk]
    have hb : |coeff n| ≤ c := by
      by_cases hn₀ : n = 0
      · simpa only [hn₀,hz,abs_zero] using hc.le
      · obtain ⟨j,hj⟩ := derivativeOrder_surjOn (Nat.pos_of_ne_zero hn₀) hnk
        let hex : ∃ j : SeedOrder k, derivativeOrder j = n := ⟨j,hj⟩
        unfold coeff
        rw [dif_pos hex, abs_div, abs_of_pos hw, abs_mul,
          abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ H) _)]
        apply (div_le_iff₀ hw).mpr
        have hp : 0 < H ^ derivativeOrder hex.choose := by positivity
        exact (by simpa only [hex.choose_spec] using ((lt_div_iff₀ hp).mp (he hex.choose)).le)
    exact (mul_le_mul_of_nonneg_left hb ht).trans (mul_le_of_le_one_left hc.le ht₁)

end
end PaperI.WideRibbon
