import HNComplete
import RGHeight
namespace PaperII.Finite9
open PaperI

theorem clear_columns {n s : ℕ} {A : List ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    {deg : Fin n → ℕ} (hs : ∑ j, deg j = s)
    (he : ∀ i j, M i j * 6^(deg j) = (Finite78.LU.mat A : Matrix (Fin n) (Fin n) ℕ) i j) :
    ∃ z : ℤ, M.det * (6:ℚ)^s = z := by
  let Z : Matrix (Fin n) (Fin n) ℤ := fun r j => Finite78.LU.mat A r j
  have h : Matrix.of (fun r j => (6:ℚ)^(deg j) * M r j) =
      (Int.castRingHom ℚ).mapMatrix Z := by
    ext r j
    rw [Matrix.of_apply,mul_comm,he]
    change (_ : ℚ) = (((Finite78.LU.mat A r j : ℕ) : ℤ) : ℚ)
    rw [Int.cast_natCast]
  have ha := congrArg Matrix.det h
  rw [Matrix.det_mul_row,Finset.prod_pow_eq_pow_sum,hs,
    ← RingHom.map_det,mul_comm] at ha
  have hb : (M).det * (6:ℚ)^s = Z.det := ha
  exact ⟨Z.det,hb⟩

theorem top_character (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    ∃ z : ℤ, z ≠ 0 ∧ ((topQ i).det : ℝ) * 6^495 = z := by
  obtain ⟨A,hM,_⟩ := certificates i hi
  obtain ⟨z,hb⟩ := clear_columns degree_sum (checked_entries hi hM)
  refine ⟨z,?_,?_⟩
  · have hn := mul_ne_zero (top_det i hi).1
      (pow_ne_zero 495 (by norm_num : (6:ℚ) ≠ 0))
    rw [hb] at hn
    exact_mod_cast hn
  · have hc := congrArg (Rat.cast : ℚ → ℝ) hb
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast] using hc

theorem int_character (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    ∃ z : ℤ, z ≠ 0 ∧ ((rationalMinor i).det : ℝ) * 6^1485 = z := by
  obtain ⟨u,hu,he⟩ := Finite78.int_character 8 i (by decide) hi
  obtain ⟨v,hv,hf⟩ := top_character i hi
  refine ⟨u*v,mul_ne_zero hu hv,?_⟩
  rw [lift_det,Rat.cast_mul,Int.cast_mul,show 1485 = 3*chi 8 + 495 by decide,
    pow_add,mul_mul_mul_comm,he,hf]

theorem half_loss (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    1 ≤ (2:ℝ)^3900 * (|((rationalMinor i).det : ℝ)| / 2) := by
  obtain ⟨z,hn,hz⟩ := int_character i hi
  have hz' : (1:ℝ) ≤ |(z:ℝ)| := by
    have hh : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hn; omega
    exact_mod_cast hh
  have hnat : 2 * 6^1485 ≤ (2:ℕ)^3900 := by
    decide +kernel
  have hreal : 2 * (6:ℝ)^1485 ≤ (2:ℝ)^3900 := by exact_mod_cast hnat
  rw [← hz,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 6^1485)] at hz'
  refine hz'.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  convert mul_le_mul_of_nonneg_right hreal (abs_nonneg ((rationalMinor i).det : ℝ)) using 1
  ring

#print axioms clear_columns
#print axioms top_character
#print axioms int_character
#print axioms half_loss
end PaperII.Finite9

