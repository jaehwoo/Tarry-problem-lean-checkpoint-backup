import SXUniform
import SXBlocks

/-! First choose the ordinary determinant margins at the nine prescribed
models. The free coordinates are then controlled by the character
identities on the zero-weight scales. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SVChart (inputEquiv continuous_coordinate_neighborhood continuous_source_entry
  continuous_det_function diagonalState exists_uniform_inverse_power)
namespace PaperII.SRChart

def CorrectTable := ∀ m : Model, |(minorMatrix m (modelStates m)).det| = expected m

theorem center_window (exact_table : CorrectTable) (m : Model) :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ h : Fin (sampleCount m) → Fin 6 → ℝ,
      (∀ t j, |h t j - modelStates m t j| ≤ (P^K)⁻¹) →
      expected m / 2 ≤ |(minorMatrix m h).det| := by
  have hc : Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => (minorMatrix m h).det) :=
    (continuous_det_function 83).comp (continuous_pi fun i => continuous_pi fun j =>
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

theorem Mf_window (ht : CorrectTable) :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ h : Fin 4 → Fin 6 → ℝ,
      (∀ t, |h t 0 - modelStates .Mf t 0| ≤ (P^K)⁻¹) →
      (∀ t, |h t 5 - modelStates .Mf t 5| ≤ (P^K)⁻¹) →
      expected .Mf / 2 ≤ |(minorMatrix .Mf h).det| := by
  obtain ⟨K,hK⟩ := center_window ht .Mf
  refine ⟨K,?_⟩
  intro P hP h ha hf
  let x := fun t j => if j = (0 : Fin 6) ∨ j = 5 then h t j else modelStates .Mf t j
  rw [XY.mixed_grade h x (fun _ => (if_pos (Or.inl rfl)).symm)
    (fun _ => (if_pos (Or.inr rfl)).symm)]
  refine hK P hP x ?_
  intro t j
  by_cases hj : j = 0 ∨ j = 5
  · rw [show x t j = h t j from if_pos hj]
    rcases hj with rfl|rfl
    · exact ha t
    · exact hf t
  have h0 : 0 < P := by linarith
  rw [show x t j = modelStates .Mf t j from if_neg hj,sub_self,abs_zero]
  positivity

theorem middle_close {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (h : Fin 4 → Fin 6 → ℝ)
    (ha : ∀ t, |h t 0| ≤ δ^2/B)
    (hb : ∀ t, |h t 1 - modelStates .Pf t 1| ≤ δ)
    (hc : ∀ t, |h t 2 - modelStates .Pf t 2| ≤ δ)
    (hd : ∀ t, |h t 3| ≤ B) (he : ∀ t, |h t 4| ≤ B)
    (hf : ∀ t, |h t 5 - modelStates .Pf t 5| ≤ δ) :
    ∀ t j, |diagonalState ![1,δ/B,1] (h t) j - modelStates .Pf t j| ≤ δ := by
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

#print axioms Mf_window
#print axioms middle_close

theorem middle_fixed (h : Fin 4 → Fin 6 → ℝ) (s : ℝ) (hs : 0 < s) :
    (minorMatrix .Pf (fun t => diagonalState ![1,s,1] (h t))).det =
      (minorMatrix .Pf h).det := by
  have hfactor : Model.factor .Pf 1 s 1 = 1 := by
    simp [Model.factor,exponents,hs.ne']
  rw [character .Pf one_ne_zero hs.ne' one_ne_zero h,hfactor,one_mul]

theorem Pf_window (ht : CorrectTable) :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin 4 → Fin 6 → ℝ,
      (∀ t, |h t 0| ≤ ((P^K)⁻¹)^2/B) →
      (∀ t, |h t 1 - modelStates .Pf t 1| ≤ (P^K)⁻¹) →
      (∀ t, |h t 2 - modelStates .Pf t 2| ≤ (P^K)⁻¹) →
      (∀ t, |h t 3| ≤ B) → (∀ t, |h t 4| ≤ B) →
      (∀ t, |h t 5 - modelStates .Pf t 5| ≤ (P^K)⁻¹) →
      expected .Pf / 2 ≤ |(minorMatrix .Pf h).det| := by
  obtain ⟨K,hK⟩ := center_window ht .Pf
  refine ⟨K,?_⟩
  intro P hP B hB h ha hb hc hd he hf
  have h0 : 0 < P := by linarith
  have hδ : 0 < (P^K)⁻¹ := by positivity
  rw [← middle_fixed h _ (div_pos hδ hB)]
  exact hK P hP _ (middle_close hδ hB h ha hb hc hd he hf)

#print axioms middle_fixed
#print axioms Pf_window

theorem all_margins (ht : CorrectTable) : ∃ k : Model → ℕ, ∀ c, Margin c (k c) := by
  suffices h : ∀ c, ∃ k, Margin c k from Classical.axiomOfChoice h
  intro m
  obtain ⟨k,hk⟩ := center_window ht m
  cases m
  · obtain ⟨l,hl⟩ := Mf_window ht
    exact ⟨l,fun P hP _ _ h hc => hl P hP h hc.1 hc.2⟩
  · obtain ⟨l,hl⟩ := Pf_window ht
    refine ⟨l,?_⟩
    rintro P hP B hB h ⟨ha,hb,hc,hd,he,hf⟩
    exact hl P hP B hB h ha hb hc hd he hf
  · exact ⟨k,fun P hP _ _ h hc => hk P hP h hc⟩
  · exact Pa_margin ht
  all_goals exact ⟨k,fun P hP _ _ h hc => hk P hP h hc⟩

#print axioms center_window
#print axioms Pa_margin
#print axioms Me_margin
#print axioms all_margins
end PaperII.SRChart
