import AFrozenPath

/-! Trim only coordinates which are allowed to vary independently.
The two extra dilations have determinant character one. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState diagonal_deriv)
namespace PaperII.AChart.Triangular

def trim : Model → ℝ → Fin 3 → ℝ
  | .Pa,s => ![1,1,s]
  | .Me,s => ![s,1,s]
  | _,_ => ![1,1,1]

theorem trim_ne (m : Model) {s : ℝ} (hs : 0 < s) (i : Fin 3) : trim m s i ≠ 0 := by
  cases m <;> fin_cases i <;> simp [trim,hs.ne']

variable {g r : ℝ → Gp} {ε E x : ℝ}

theorem Flow.diagonal (hg : Flow g r) (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    Flow (fun t => diagonalState s (g t)) (fun t => diagonalState s (r t)) := by
  refine ⟨?_,fun t ht => diagonal_deriv s hs (hg.2 t ht)⟩
  ext i
  fin_cases i <;> simp [hg.1,diagonalState]

theorem unshrink (hε : 0 < ε) (hE : 0 < E) (h : |ε/E*x| ≤ ε) : |x| ≤ E := by
  rw [abs_mul,abs_of_pos (div_pos hε hE)] at h
  apply le_of_mul_le_mul_left _ (div_pos hε hE)
  rw [div_mul_cancel₀ _ hE.ne']
  exact h

theorem unenlarge (hε : 0 < ε) (hE : 0 < E) (h : |1/(ε/E)*x| ≤ ε) : |x| ≤ ε^2/E := by
  rw [abs_mul,abs_of_pos (show 0 < 1/(ε/E) by positivity),one_div,
    inv_mul_le_iff₀ (div_pos hε hE)] at h
  exact h.trans_eq (by ring)

theorem untrim (m : Model) (hε : 0 < ε) (hE : 0 < E) (v : Fin m.m → Gp)
    (hv : ∀ i j, |diagonalState (trim m (ε/E)) (v i) j - modelStates m i j| ≤ ε) :
    Window m ε E v := by
  have hs := (div_pos hε hE).ne'
  cases m
  · intro i
    refine ⟨?_,unenlarge hε hE ?_,?_,unenlarge hε hE ?_,?_,unshrink hε hE ?_⟩
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 0
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 1
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 2
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 3
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 4
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 5
  case Me =>
    intro i
    refine ⟨unshrink hε hE ?_,?_,unshrink hε hE ?_,unenlarge hε hE ?_,?_,unshrink hε hE ?_⟩
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 0
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ,hs] using hv i 1
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 2
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 3
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 4
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 5
  all_goals
    intro i j
    have eq : diagonalState ![1,1,1] (v i) = v i := by
      ext k
      fin_cases k <;> simp [diagonalState]
    simpa only [trim,eq] using hv i j

#print axioms trim_ne
#print axioms Flow.diagonal
#print axioms unshrink
#print axioms unenlarge
#print axioms untrim
end PaperII.AChart.Triangular
