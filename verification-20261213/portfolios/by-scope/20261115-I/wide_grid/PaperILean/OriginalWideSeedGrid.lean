import PaperILean.CollarSeedGrid

/-! The fixed horizontal-shear seed net of Paper I I2540. Coordinates are
raw derivatives. The center value is fixed at zero. -/

namespace PaperI.WideRibbon

open scoped BigOperators
noncomputable section

abbrev SeedOrder (k : ℕ) := Unit ⊕ Fin (k - 1)

def derivativeOrder {k : ℕ} : SeedOrder k → ℕ
  | .inl _ => 1
  | .inr j => j + 2

def countOrder {k : ℕ} : SeedOrder k → ℕ
  | .inl _ => 1
  | .inr _ => 2

def mesh {k : ℕ} (c w H : ℝ) (j : SeedOrder k) : ℝ :=
  c * w / H ^ derivativeOrder j

def gridRadius {k : ℕ} (M c H : ℝ) (j : SeedOrder k) : ℤ :=
  ⌈(M / c) * H ^ countOrder j⌉

def seedGrid (k : ℕ) (M c H : ℝ) : Finset (SeedOrder k → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (-gridRadius M c H j) (gridRadius M c H j)

def rounded {k : ℕ} (c w H : ℝ) (a : SeedOrder k → ℤ) (j : SeedOrder k) : ℝ :=
  (a j : ℝ) * mesh c w H j

private theorem countOrder_sum {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : SeedOrder k, countOrder j = 2 * k - 1 := by
  simp [Fintype.sum_sum_type, countOrder, Nat.mul_comm _ 2]
  omega

private theorem gridFactor {k : ℕ} {M c H : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hH : 1 ≤ H)
    (j : SeedOrder k) :
    ((Finset.Icc (-gridRadius M c H j) (gridRadius M c H j)).card : ℝ) ≤
      (2 * (M / c) + 3) * H ^ countOrder j := by
  let q := (M / c) * H ^ countOrder j
  let n := gridRadius M c H j
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hn : 0 ≤ n := Int.ceil_nonneg hq
  have hn' : (n : ℝ) ≤ q + 1 := (Int.ceil_lt_add_one q).le
  have hpow : 1 ≤ H ^ countOrder j := one_le_pow₀ hH
  have hcard : ((Finset.Icc (-n) n).card : ℝ) = 2 * (n : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ n + 1 - (-n) := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    push_cast
    ring
  change ((Finset.Icc (-n) n).card : ℝ) ≤ _
  rw [hcard]
  dsimp only [q] at hn'
  linarith

theorem seedGrid_card {k : ℕ} {M c H : ℝ} (hk : 1 ≤ k)
    (hM : 0 ≤ M) (hc : 0 < c) (hH : 1 ≤ H) :
    ((seedGrid k M c H).card : ℝ) ≤ (2 * (M / c) + 3) ^ k * H ^ (2*k-1) := by
  have hcard : Fintype.card (SeedOrder k) = k := by
    simp [Fintype.card_sum]
    omega
  rw [seedGrid, Fintype.card_piFinset]
  push_cast
  refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ =>
    gridFactor hM hc hH j)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
    Finset.prod_pow_eq_pow_sum, countOrder_sum hk]

theorem seedGrid_round {k : ℕ} {M c w H : ℝ} (hc : 0 < c) (hw : 0 < w) (hH : 1 ≤ H)
    (u : SeedOrder k → ℝ) (hu : ∀ j, |u j| * H ^ derivativeOrder j ≤ M * w * H ^ countOrder j) :
    ∃ a ∈ seedGrid k M c H, ∀ j, |rounded c w H a j - u j| < mesh c w H j := by
  let a : SeedOrder k → ℤ := fun j => ⌊u j / mesh c w H j⌋
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hm (j : SeedOrder k) : 0 < mesh c w H j := by unfold mesh; positivity
  refine ⟨a, ?_, ?_⟩
  · rw [seedGrid, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hb : |u j / mesh c w H j| ≤ (M / c) * H ^ countOrder j := by
      rw [abs_div, abs_of_pos (hm j), mesh, div_div_eq_mul_div]
      apply (div_le_iff₀ (mul_pos hc hw)).mpr
      calc
        |u j| * H ^ derivativeOrder j ≤ M * w * H ^ countOrder j := hu j
        _ = (M / c * H ^ countOrder j) * (c * w) := by field_simp; ring
    obtain ⟨hlow, hhigh⟩ := abs_le.mp hb
    change -gridRadius M c H j ≤ ⌊u j / mesh c w H j⌋ ∧
      ⌊u j / mesh c w H j⌋ ≤ gridRadius M c H j
    constructor
    · apply Int.le_floor.mpr
      rw [Int.cast_neg]
      exact (neg_le_neg (Int.le_ceil _)).trans hlow
    · exact (Int.floor_le_floor hhigh).trans (Int.floor_le_ceil _)
  · intro j
    rw [abs_sub_comm]
    have hn := Int.sub_floor_div_mul_nonneg (u j) (hm j)
    simpa [rounded, a, abs_of_nonneg hn] using Int.sub_floor_div_mul_lt (u j) (hm j)

/-- At a centered endpoint the first seed derivative is measured relative
to the actual null slope. Higher raw derivatives are unchanged by this
linear normalization. The bounds of I2517 supply the input to the same
fixed net when `M` bounds the two powers of `P`. -/
theorem seedGrid_literal_input {k : ℕ} {w H M D C₁ C₂ : ℝ}
    (hH : 1 ≤ H) (hw : 0 < w) (hC₂ : 0 ≤ C₂)
    (hM₁ : C₁ ≤ M) (hM₂ : C₂*C₂ ≤ M) (hD : D ≤ C₂*w*H)
    (u : SeedOrder k → ℝ) (hfirst : |u (.inl ())| ≤ C₁*w)
    (hrest : ∀ j : Fin (k-1), |u (.inr j)| ≤ C₂*D*H / H ^ derivativeOrder (.inr j)) :
    ∀ j, |u j| * H ^ derivativeOrder j ≤ M * w * H ^ countOrder j := by
  intro j
  cases j with
  | inl j =>
    cases j
    simpa [derivativeOrder, countOrder] using
      mul_le_mul_of_nonneg_right (hfirst.trans (mul_le_mul_of_nonneg_right hM₁ hw.le))
        (by linarith : 0 ≤ H)
  | inr j =>
    have hH' : 0 < H := by linarith
    have h₁ := (le_div_iff₀ (pow_pos hH' _)).mp (hrest j)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hC₂) hH'.le
    calc
      |u (.inr j)| * H ^ derivativeOrder (.inr j) ≤ C₂ * D * H := h₁
      _ ≤ C₂ * (C₂ * w * H) * H := h₂
      _ = (C₂ * C₂) * w * H ^ countOrder (.inr j) := by simp [countOrder]; ring
      _ ≤ M * w * H ^ countOrder (.inr j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₂ hw.le) (by positivity)

end
end PaperI.WideRibbon
