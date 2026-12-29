import HXComplete

namespace PaperII.Finite10

theorem int_character (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    ∃ z : ℤ, z ≠ 0 ∧ ((rationalMinor i).det : ℝ) * 6^2145 = z := by
  obtain ⟨A,hM,_⟩ := certificates i hi
  exact int_character_of_entries i hi A hM (all_det i hi)

theorem half_loss (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    1 ≤ (2:ℝ)^5600 * (|((rationalMinor i).det : ℝ)| / 2) := by
  obtain ⟨A,hM,_⟩ := certificates i hi
  exact half_loss_of_entries i hi A hM (all_det i hi)

#print axioms int_character
#print axioms half_loss
end PaperII.Finite10
