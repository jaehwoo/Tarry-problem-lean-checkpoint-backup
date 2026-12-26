import ThinDomain

/-! A grid count for the nine entries of a normalized frame and the three
coordinates of its normalized center. The last cell includes the upper
endpoint even when the side length is an integer number of mesh steps. -/

noncomputable section
namespace PaperI.Incidence

private theorem grid_fibers {κ β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset κ) (code : κ → β) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i ∈ s, ((s.filter fun j => code j = code i).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ (Fintype.card β : ℝ) * L := by
  have each (b : β) : ((s.filter fun j => code j = b).card : ℝ) ≤ L := by
    rcases (s.filter fun j => code j = b).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · simpa [h0] using hL
    · obtain ⟨hi, eq⟩ := Finset.mem_filter.mp hi
      rw [← eq]
      exact h i hi
  calc
    (s.card : ℝ) = ∑ b : β, ((s.filter fun j => code j = b).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise
        (f := code) (s := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    _ ≤ ∑ _b : β, L := Finset.sum_le_sum fun b _ => each b
    _ = _ := by simp

private theorem grid_mesh {M d x y : ℝ} (hd : 0 < d) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (he : ⌊d * (x + M)⌋₊ = ⌊d * (y + M)⌋₊) : |x - y| ≤ d⁻¹ := by
  have hx0 := Nat.floor_le (mul_nonneg hd.le (show 0 ≤ x + M by linarith [(abs_le.mp hx).1]))
  have hy0 := Nat.floor_le (mul_nonneg hd.le (show 0 ≤ y + M by linarith [(abs_le.mp hy).1]))
  have hx1 := Nat.lt_floor_add_one (d * (x + M))
  have hy1 := Nat.lt_floor_add_one (d * (y + M))
  rw [he] at hx0 hx1
  rw [← one_div, le_div_iff₀ hd, ← abs_of_pos hd, ← abs_mul, abs_le]
  constructor <;> linarith only [hx0, hy0, hx1, hy1]

theorem grid_count {κ : Type*} (s : Finset κ) (f : κ → Fin 12 → ℝ) {M L : ℝ}
    (hM : 2 ≤ M) (hL : 0 ≤ L) (hf : ∀ i ∈ s, ∀ x, |f i x| ≤ M)
    (hc : ∀ i ∈ s, ((s.filter fun j => ∀ x, |f j x - f i x| ≤ (16*M)⁻¹).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ ((33:ℝ)^12 * L) * M^24 := by
  let d := 16*M
  have hd : 0 < d := by dsimp [d]; linarith
  let top := ⌊d * (2*M)⌋₊
  let ix (x : ℝ) := ⌊d * (x+M)⌋₊
  let code (i : κ) (x : Fin 12) : Fin (top + 1) :=
    ⟨min (ix (f i x)) top, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have val (i : κ) (hi : i ∈ s) (x : Fin 12) : (code i x).val = ix (f i x) := by
    apply min_eq_left
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (show f i x + M ≤ 2*M by linarith only [(abs_le.mp (hf i hi x)).2]) hd.le)
  have count : (s.card : ℝ) ≤ (Fintype.card (Fin 12 → Fin (top+1)) : ℝ) * L := by
    apply grid_fibers s code hL
    intro i hi
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hc i hi)
    intro j hj
    obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj, fun x => grid_mesh hd (hf j hj x) (hf i hi x) ?_⟩
    change ix (f j x) = ix (f i x)
    rw [← val j hj, ← val i hi, he]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at count
  have htop : ((top+1 : ℕ) : ℝ) ≤ 33 * M^2 := by
    have h := Nat.floor_le (mul_nonneg hd.le (show 0 ≤ 2*M by linarith))
    change (top : ℝ) ≤ d * (2*M) at h
    dsimp [d] at h
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith
  refine count.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) htop 12) hL).trans_eq ?_)
  ring

#print axioms grid_count
end PaperI.Incidence
