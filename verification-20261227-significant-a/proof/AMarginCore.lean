import AUniform

/-! First choose the ordinary determinant margins at the six prescribed
models. The free coordinates are then controlled by the character
identities on the two zero-weight scales. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (inputEquiv continuous_coordinate_neighborhood continuous_source_entry
  continuous_det_function diagonalState exists_uniform_inverse_power)
namespace PaperII.AChart

def CorrectTable := ∀ m : Model, |(minorMatrix m (modelStates m)).det| = expected m

theorem center_window (exact_table : CorrectTable) (m : Model) :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ h : Fin (sampleCount m) → Fin 6 → ℝ,
      (∀ t j, |h t j - modelStates m t j| ≤ (P^K)⁻¹) →
      expected m / 2 ≤ |(minorMatrix m h).det| := by
  have hc : Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => (minorMatrix m h).det) :=
    (continuous_det_function 34).comp (continuous_pi fun i => continuous_pi fun j =>
      (continuous_source_entry (inputEquiv j) (literalRows m i).2).comp
        (continuous_apply (literalRows m i).1))
  have h0 : (minorMatrix m (modelStates m)).det ≠ 0 :=
    abs_pos.mp ((expected_pos m).trans_eq (exact_table m).symm)
  obtain ⟨δ,hδ,h⟩ := continuous_coordinate_neighborhood _ hc _ h0
  obtain ⟨K,hK⟩ := exists_uniform_inverse_power δ hδ
  refine ⟨K,?_⟩
  intro P hP u hu
  have hw := hK P hP
  rw [Real.rpow_neg (by linarith),Real.rpow_natCast] at hw
  rw [← exact_table m]
  exact h u (fun t j => (hu t j).trans hw.le)

theorem Pa_margin (ht : CorrectTable) : ∃ k, Margin .Pa k := by
  obtain ⟨k,hk⟩ := center_window ht .Pa
  refine ⟨k,?_⟩
  intro P hP B hB h hc
  have h0 : 0 < P := by linarith
  have hδ : 0 < (P^k)⁻¹ := by positivity
  rw [← third_fixed h (div_pos hδ hB)]
  exact hk P hP _ (Pa_close hδ hB h hc)

theorem Me_margin (ht : CorrectTable) :
    ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin 4 → Gp,
      MixedClose (P^k)⁻¹ B h → expected .Me/2 ≤ |(minorMatrix .Me h).det| := by
  obtain ⟨k,hk⟩ := center_window ht .Me
  refine ⟨k,?_⟩
  intro P hP B hB h hc
  have h0 : 0 < P := by linarith
  have hδ : 0 < (P^k)⁻¹ := by positivity
  rw [← outer_fixed h (div_pos hδ hB)]
  exact hk P hP _ (Me_close hδ hB h hc)

theorem all_margins (ht : CorrectTable) : ∃ k : Model → ℕ, ∀ c, Margin c (k c) := by
  suffices h : ∀ c, ∃ k, Margin c k from Classical.axiomOfChoice h
  intro m
  obtain ⟨k,hk⟩ := center_window ht m
  cases m
  · exact Pa_margin ht
  all_goals exact ⟨k,fun P hP _ _ h hc => hk P hP h hc⟩

#print axioms center_window
#print axioms Pa_margin
#print axioms Me_margin
#print axioms all_margins
end PaperII.AChart
