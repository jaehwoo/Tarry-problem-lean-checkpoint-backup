import HEComplete

/-! Uniform numerical loss from the same integer matrices as II1470.
The explicit degree sum matters here. An unspecified power clearing
the denominators would not give this numerical inequality. -/
namespace PaperII.Finite78
open PaperI

theorem int_character (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    ∃ z : ℤ, z ≠ 0 ∧ ((rationalMinor k i).det : ℝ) * 6^(3*chi k) = z := by
  obtain ⟨A,hM,_⟩ := certificates k i hk hi
  let Z : Matrix (Fin (size78 k)) (Fin (size78 k)) ℤ := fun r j => LU.mat A r j
  have h : Matrix.of (fun r j => (6:ℚ)^(degree k j) * rationalMinor k i r j) =
      (Int.castRingHom ℚ).mapMatrix Z := by
    ext r j
    rw [Matrix.of_apply,mul_comm,checked_entries hk hi hM]
    change (_ : ℚ) = (((LU.mat A r j : ℕ) : ℤ) : ℚ)
    rw [Int.cast_natCast]
  have ha := congrArg Matrix.det h
  rw [Matrix.det_mul_row,Finset.prod_pow_eq_pow_sum,degree_sum k hk,
    ← RingHom.map_det,mul_comm] at ha
  have hb : (rationalMinor k i).det * (6:ℚ)^(3*chi k) = Z.det := ha
  refine ⟨Z.det,?_,?_⟩
  · have hn := mul_ne_zero (all_det k i hk hi).1
      (pow_ne_zero (3 * chi k) (by norm_num : (6:ℚ) ≠ 0))
    rw [hb] at hn
    exact_mod_cast hn
  · exact_mod_cast congrArg (Rat.castHom ℝ) hb

theorem half_loss (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    1 ≤ (2:ℝ)^2600 * (|((rationalMinor k i).det : ℝ)| / 2) := by
  obtain ⟨z,hn,hz⟩ := int_character k i hk hi
  have hz' : (1:ℝ) ≤ |(z:ℝ)| := by
    have hh : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hn; omega
    exact_mod_cast hh
  have hnat : 2 * 6^(3*chi k) ≤ (2:ℕ)^2600 := by
    rcases hk with rfl | rfl <;> decide +kernel
  have hreal : 2 * (6:ℝ)^(3*chi k) ≤ (2:ℝ)^2600 := by exact_mod_cast hnat
  rw [← hz,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 6^(3*chi k))] at hz'
  refine hz'.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  convert mul_le_mul_of_nonneg_right hreal (abs_nonneg ((rationalMinor k i).det : ℝ)) using 1
  ring

#print axioms int_character
#print axioms half_loss
end PaperII.Finite78

