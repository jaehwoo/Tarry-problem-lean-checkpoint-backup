import SXSigned

/-! Stability with the freedoms at II1307–1405. Conjugation by the
third-axis or joint first- and third-axis scale leaves the respective
minor unchanged. This lets the estimate use an ordinary coordinate
neighborhood even when the discarded shifts are large. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SVChart (diagonalState)
namespace PaperII.SRChart
attribute [local irreducible] minorMatrix

theorem third_fixed (h : Fin 4 → Gp) {s : ℝ} (hs : 0 < s) :
    (minorMatrix .Pa (fun t => diagonalState ![1,1,s] (h t))).det =
      (minorMatrix .Pa h).det := by
  have hf : Model.factor .Pa 1 1 s = 1 := by
    simp [Model.factor,exponents,hs.ne']
  rw [character .Pa one_ne_zero one_ne_zero hs.ne' h,hf,one_mul]

theorem outer_fixed (h : Fin 4 → Gp) {s : ℝ} (hs : 0 < s) :
    (minorMatrix .Me (fun t => diagonalState ![s,1,s] (h t))).det =
      (minorMatrix .Me h).det := by
  have hf : Model.factor .Me s 1 s = 1 := by
    change s^126*1^126*s^126/(s^50*1^27*s^202) = 1
    rw [div_eq_iff (by positivity)]
    ring
  rw [character .Me hs.ne' one_ne_zero hs.ne' h,hf,one_mul]

variable {δ B : ℝ}
theorem shrink {x : ℝ} (hδ : 0 < δ) (hb : 0 < B) (hx : |x| ≤ B) :
    |δ/B*x| ≤ δ := by
  rw [abs_mul, abs_of_pos (div_pos hδ hb)]
  exact (mul_le_mul_of_nonneg_left hx (div_pos hδ hb).le).trans_eq (div_mul_cancel₀ δ hb.ne')

theorem enlarge {x : ℝ} (hδ : 0 < δ) (hb : 0 < B) (hx : |x| ≤ δ^2/B) :
    |1/(δ/B)*x| ≤ δ := by
  have h := div_pos hδ hb
  rw [abs_mul,abs_of_pos (show (0:ℝ)<1/(δ/B) by positivity),one_div,inv_mul_le_iff₀ h]
  exact hx.trans_eq (by ring)

theorem Pa_close (hδ : 0 < δ) (hB : 0 < B) (h : Fin 4 → Gp) (hc : Close .Pa δ B h) :
    ∀ t i, |diagonalState ![1,1,δ/B] (h t) i - modelStates .Pa t i| ≤ δ := by
  intro t i
  obtain ⟨ha,hb,hc',hd,he,hf⟩ := hc t
  fin_cases i
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using ha
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using enlarge hδ hB hb
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using hc'
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using enlarge hδ hB hd
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using he
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using shrink hδ hB hf

def MixedClose (δ B : ℝ) (h : Fin 4 → Gp) :=
  ∀ t, |h t 0| ≤ B ∧ |h t 1 - (t.val:ℝ)| ≤ δ ∧ |h t 2| ≤ B ∧
    |h t 3| ≤ δ^2/B ∧ |h t 4 - (t.val:ℝ)| ≤ δ ∧ |h t 5| ≤ B

theorem Me_close (hδ : 0 < δ) (hB : 0 < B) (h : Fin 4 → Gp) (hc : MixedClose δ B h) :
    ∀ t i, |diagonalState ![δ/B,1,δ/B] (h t) i - modelStates .Me t i| ≤ δ := by
  intro t i
  obtain ⟨ha,hb,hc',hd,he,hf⟩ := hc t
  have hs := (div_pos hδ hB).ne'
  fin_cases i
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using shrink hδ hB ha
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ,hs] using hb
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using shrink hδ hB hc'
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using enlarge hδ hB hd
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using he
  · simpa [diagonalState,modelStates,modelStatesQ,normalizedStateQ] using shrink hδ hB hf

def Window : (c : Model) → ℝ → ℝ → (Fin c.m → Gp) → Prop
  | .Me, δ, B, h => MixedClose δ B h
  | c, δ, B, h => Close c δ B h

#print axioms third_fixed
#print axioms outer_fixed
#print axioms shrink
#print axioms enlarge
#print axioms Pa_close
#print axioms Me_close
end PaperII.SRChart
