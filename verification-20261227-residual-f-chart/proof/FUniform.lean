import FBlocks
import FChecks
import FScale

/-! Stability at II902 and II926. Arbitrary b,c,d,e are allowed in the
mixed test. For the parabolic test, scale the middle coordinate by δ/B.
This character has exponent 35−35=0, so the signed determinant is
unchanged. An a error of size δ²/B and d,e of size B then fit inside
the ordinary δ-neighborhood. -/
noncomputable section
open PaperI
open PaperII.DChart (inputEquiv continuous_coordinate_neighborhood continuous_source_entry
  continuous_det_function diagonalState exists_uniform_inverse_power)
namespace PaperII.FChart

theorem center_window (m : Model) :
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

theorem mixed_window :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ h : Fin 5 → Fin 6 → ℝ,
      (∀ t, |h t 0 - modelStates .M5 t 0| ≤ (P^K)⁻¹) →
      (∀ t, |h t 5 - modelStates .M5 t 5| ≤ (P^K)⁻¹) →
      expected .M5 / 2 ≤ |(minorMatrix .M5 h).det| := by
  obtain ⟨K,hK⟩ := center_window .M5
  refine ⟨K,?_⟩
  intro P hP h ha hf
  let x := fun t j => if j = (0 : Fin 6) ∨ j = 5 then h t j else modelStates .M5 t j
  rw [mixed_grade h x (fun _ => (if_pos (Or.inl rfl)).symm)
    (fun _ => (if_pos (Or.inr rfl)).symm)]
  refine hK P hP x ?_
  intro t j
  by_cases hj : j = 0 ∨ j = 5
  · rw [show x t j = h t j from if_pos hj]
    rcases hj with rfl|rfl
    · exact ha t
    · exact hf t
  have h0 : 0 < P := by linarith
  rw [show x t j = modelStates .M5 t j from if_neg hj,sub_self,abs_zero]
  positivity

theorem middle_close {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (h : Fin 4 → Fin 6 → ℝ)
    (ha : ∀ t, |h t 0| ≤ δ^2/B)
    (hb : ∀ t, |h t 1 - modelStates .P4 t 1| ≤ δ)
    (hc : ∀ t, |h t 2 - modelStates .P4 t 2| ≤ δ)
    (hd : ∀ t, |h t 3| ≤ B) (he : ∀ t, |h t 4| ≤ B)
    (hf : ∀ t, |h t 5 - modelStates .P4 t 5| ≤ δ) :
    ∀ t j, |diagonalState ![1,δ/B,1] (h t) j - modelStates .P4 t j| ≤ δ := by
  intro t j
  have hm : 0 < δ / B := div_pos hδ hB
  have hs {a : ℝ} (h : |a| ≤ B) : |δ / B * a| ≤ δ := by
    rw [abs_mul,abs_of_pos hm]
    exact (mul_le_mul_of_nonneg_left h hm.le).trans_eq (div_mul_cancel₀ δ hB.ne')
  have ha' : |1 / (δ/B) * h t 0| ≤ δ := by
    rw [abs_mul,abs_of_pos (show (0:ℝ)<1/(δ/B) by positivity),one_div,inv_mul_le_iff₀ hm]
    exact (ha t).trans_eq (by ring)
  fin_cases j
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using ha'
  · simpa [diagonalState] using hb t
  · simpa [diagonalState] using hc t
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using hs (hd t)
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using hs (he t)
  · simpa [diagonalState] using hf t

#print axioms center_window
#print axioms mixed_window
#print axioms middle_close

theorem middle_fixed (h : Fin 4 → Fin 6 → ℝ) (s : ℝ) (hs : 0 < s) :
    (minorMatrix .P4 (fun t => diagonalState ![1,s,1] (h t))).det =
      (minorMatrix .P4 h).det := by
  have hfactor : Model.factor .P4 1 s 1 = 1 := by
    simp [Model.factor,exponents,hs.ne']
  rw [character .P4 one_ne_zero hs.ne' one_ne_zero h,hfactor,one_mul]

theorem parab_window :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin 4 → Fin 6 → ℝ,
      (∀ t, |h t 0| ≤ ((P^K)⁻¹)^2/B) →
      (∀ t, |h t 1 - modelStates .P4 t 1| ≤ (P^K)⁻¹) →
      (∀ t, |h t 2 - modelStates .P4 t 2| ≤ (P^K)⁻¹) →
      (∀ t, |h t 3| ≤ B) → (∀ t, |h t 4| ≤ B) →
      (∀ t, |h t 5 - modelStates .P4 t 5| ≤ (P^K)⁻¹) →
      expected .P4 / 2 ≤ |(minorMatrix .P4 h).det| := by
  obtain ⟨K,hK⟩ := center_window .P4
  refine ⟨K,?_⟩
  intro P hP B hB h ha hb hc hd he hf
  have h0 : 0 < P := by linarith
  have hδ : 0 < (P^K)⁻¹ := by positivity
  rw [← middle_fixed h _ (div_pos hδ hB)]
  exact hK P hP _ (middle_close hδ hB h ha hb hc hd he hf)

#print axioms middle_fixed
#print axioms parab_window
end PaperII.FChart
