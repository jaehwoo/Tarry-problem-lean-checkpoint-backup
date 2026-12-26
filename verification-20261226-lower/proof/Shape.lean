import State
noncomputable section
namespace PaperII.Regular

/-- The ordered tangent components are (12,13,23), here indexed from zero. -/
def pair (i j : I) : I := if i = 0 then (if j = 1 then 0 else 1) else 2

def nmat (r : I → I → ℝ) (u : V) (i j : I) : ℝ :=
  if i < j then u (pair i j) else if j < i then -(r j i)^2 * u (pair j i) else 0

def omega (r : I → I → ℝ) (u : V) : M := tensor fun p =>
  if p.1 < p.2 then r p.1 p.2 * u (pair p.1 p.2)
  else if p.2 < p.1 then -r p.2 p.1 * u (pair p.2 p.1) else 0

def direction (r : I → I → ℝ) (h u : V) : Shift := (fun i => h i, nmat r u)

theorem direction_le (r : I → I → ℝ) (hr : ∀ i j, i < j → |r i j| ≤ 1)
    (h u : V) (hh : ‖h‖ ≤ 1) (hu : ‖u‖ ≤ 1) : ‖direction r h u‖ ≤ 1 := by
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (PiLp.norm_apply_le h i).trans hh)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    change ‖nmat r u i j‖ ≤ 1
    unfold nmat
    split
    · exact (PiLp.norm_apply_le u _).trans hu
    split
    · rename_i hji
      rw [norm_mul, norm_neg, norm_pow, Real.norm_eq_abs (r j i)]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (hr j i hji)) (norm_nonneg _)
        ((PiLp.norm_apply_le u _).trans hu)
    · simp

abbrev Out := I ⊕ (I × I) ⊕ (I × I × I) ⊕ I ⊕ (I × I)
abbrev Result := EuclideanSpace ℝ Out
def aug (x : Jet) (c : V) (o : M) : Result :=
  tensor (Sum.elim (fun i => x.1 i) (Sum.elim (fun i => x.2.1 i)
    (Sum.elim (fun i => x.2.2 i) (Sum.elim (fun i => c i) (fun i => o i)))))

theorem aug_sq (x : Jet) (c : V) (o : M) :
    ‖aug x c o‖ ^ 2 = ‖x.1‖^2 + (‖x.2.1‖^2 + (‖x.2.2‖^2 + (‖c‖^2 + ‖o‖^2))) := by
  simp only [PiLp.norm_sq_eq_of_L2, aug, tensor_get, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem aug_sub (x y : Jet) (c : V) (o : M) :
    aug x c o - aug y c o = aug (x-y) 0 0 := by
  ext i
  rcases i with i|i|i|i|i <;> simp [aug]

theorem aug_bound (x : Jet) : ‖aug x 0 0‖ ≤ 2 * ‖x‖ := by
  have h₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have h₂ : ‖x.2.1‖ ≤ ‖x‖ := (le_max_left _ ‖x.2.2‖).trans (le_max_right ‖x.1‖ _)
  have h₃ : ‖x.2.2‖ ≤ ‖x‖ := (le_max_right ‖x.2.1‖ _).trans (le_max_right ‖x.1‖ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [aug_sq]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,
    pow_le_pow_left₀ (norm_nonneg _) h₂ 2, pow_le_pow_left₀ (norm_nonneg _) h₃ 2]

theorem adjoin_rows (x : Jet) (c : V) (o : M) :
    ‖aug (0,x.2) 0 o‖ ≤ ‖aug x c o‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [aug_sq, aug_sq]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖c‖]
