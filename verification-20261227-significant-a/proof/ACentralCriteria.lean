import ACentralRates

/-! Sufficient scalar conditions for the five normalized rate windows.
The first case does not use a lower bound on α+βγ. For the last two
cases these are only tests of the triangular comparison system. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState)
namespace PaperII.AChart.Triangular

variable {s A B D F T M ε E : ℝ} {a b d f u : ℝ → ℝ}

theorem central_mixed (hs : s ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0)
    (hε : 0 < ε) (hE : 0 < E)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, |s*a t/(M*B)| ≤ E/2048 ∧ |b t/B-1| ≤ ε/2048 ∧
      |M*d t| ≤ ε^2/(2048*E) ∧ |s*f t/M| ≤ E/2048) :
    RateWindow .Me ε E (fun t => diagonalState (inverseAxes (s*M*B) s M)
      (centralRate s (a t) (b t) (d t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hb,hd,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  have hs' := div_pos hε hE
  have shrink' {x : ℝ} (hx : |x| ≤ E/2048) : |ε/E*x| ≤ ε/2048 := by
    rw [abs_mul,abs_of_pos hs']
    exact (mul_le_mul_of_nonneg_left hx hs'.le).trans_eq (by field_simp)
  have hd' : |1/(ε/E)*(M*d t)| ≤ ε/2048 := by
    rw [abs_mul,abs_of_pos (show 0 < 1/(ε/E) by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by field_simp; ring)
  rw [mixed_rates hs hB hM]
  fin_cases i
  · simpa [trim,diagonalState,field] using shrink' ha
  · simpa [trim,diagonalState,field,hs'.ne'] using hb
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hd'
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using shrink' hf

theorem central_linear (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, |a t/A-1| ≤ ε/2048 ∧ |b t/(s*A*D)| ≤ ε/2048 ∧
      |d t/D-1| ≤ ε/2048 ∧ |s*D*f t| ≤ ε/2048) :
    RateWindow .Le ε E (fun t => diagonalState (inverseAxes (s^2*A) s (1/D))
      (centralRate s (a t) (b t) (d t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hb,hd,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [linear_rates hs hA hD]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simpa [trim,diagonalState,field] using hb
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hd
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hf

theorem central_chain (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, |a t/A-1| ≤ ε/2048 ∧ |b t/(s*A*D)| ≤ ε/2048 ∧
      |d t/D-1| ≤ ε/2048 ∧ |1/(s*D*F)| ≤ ε/2048 ∧ |f t/F-1| ≤ ε/2048) :
    RateWindow .Ce ε E (fun t => diagonalState (inverseAxes (s^3*A*D*F) (s^2*D*F) (s*F))
      (centralRate s (a t) (b t) (d t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hb,hd,he,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [chain_rates hs hA hD hF]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simpa [trim,diagonalState,field] using hb
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hd
  · simpa [trim,diagonalState,field] using he
  · simpa [trim,diagonalState,field] using hf

theorem swapped_mixed (hs : s ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |s^2*F*a t/T| ≤ ε/2048 ∧ |u t/T-1| ≤ ε/2048 ∧ |f t/F-1| ≤ ε/2048) :
    RateWindow .Md ε E (fun t => diagonalState (inverseAxes (s*T) (s^2*F) (s*F))
      (swappedRate s (a t) (u t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hu,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [swapped_mixed_rates hs hT hF]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hu
  · simp [trim,diagonalState,field,h0]
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hf

theorem swapped_chain (hs : s ≠ 0) (hA : A ≠ 0) (hF : F ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |a t/A-1| ≤ ε/2048 ∧ |u t/(s^2*A*F)| ≤ ε/2048 ∧ |f t/F-1| ≤ ε/2048) :
    RateWindow .Cd ε E (fun t => diagonalState (inverseAxes (s^3*A*F) (s^2*F) (s*F))
      (swappedRate s (a t) (u t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hu,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [swapped_chain_rates hs hA hF]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hu
  · simp [trim,diagonalState,field,h0]
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hf

#print axioms central_mixed
#print axioms central_linear
#print axioms central_chain
#print axioms swapped_mixed
#print axioms swapped_chain
end PaperII.AChart.Triangular
