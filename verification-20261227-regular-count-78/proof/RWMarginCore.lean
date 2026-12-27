import RWScale
import HEStable

/-! II1477. Compare the first Tz model by its xy-grade identity. -/
namespace PaperII.WRChart.XY
open PaperI
open PaperII.WVChart (inputEquiv_apply inputIndex)

theorem mf_rows (h : Fin 4 → Fin 6 → ℝ) :
    minorMatrix .Mf h = Finite78.sampleMatrix 8 10 (Finite78.extendFrom 10 h) := by
  funext i j
  have ht : (Finite78.literalRows 8 10 i).1 < Finite78.samples 10 := (complete .Mf).available i
  simp only [minorMatrix,Finite78.sampleMatrix,literalRows,Model.idx,
    inputEquiv_apply,inputIndex,Finite78.extendFrom,dif_pos ht]

theorem mixed_grade (h h' : Fin 4 → Fin 6 → ℝ) (ha : ∀ i, h i 0 = h' i 0)
    (hf : ∀ i, h i 5 = h' i 5) :
    (minorMatrix .Mf h).det = (minorMatrix .Mf h').det := by
  rw [mf_rows,mf_rows]
  apply Finite78.block_det 8 10 (by decide) (by decide)
  intro t ht
  rw [Finite78.extendFrom,Finite78.extendFrom,dif_pos ht,dif_pos ht]
  exact ⟨ha _,hf _⟩

#print axioms mf_rows
#print axioms mixed_grade
end PaperII.WRChart.XY

/-! Stability with the freedoms at II1425–1562. Conjugation by the
third-axis or joint first- and third-axis scale leaves the respective
minor unchanged. This lets the estimate use an ordinary coordinate
neighborhood even when the discarded shifts are large. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.WVChart (diagonalState)
namespace PaperII.WRChart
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
    change s^330*1^330*s^330/(s^141*1^75*s^519) = 1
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
end PaperII.WRChart
end

/-! First choose the ordinary determinant margins at the ten prescribed
models. The free coordinates are then controlled by the character
identities on the zero-weight scales. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.WVChart (inputEquiv continuous_coordinate_neighborhood continuous_source_entry
  continuous_det_function diagonalState exists_uniform_inverse_power)
namespace PaperII.WRChart

def CorrectTable := ∀ m : Model, |(minorMatrix m (modelStates m)).det| = expected m

theorem center_window (exact_table : CorrectTable) (m : Model) :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ h : Fin (sampleCount m) → Fin 6 → ℝ,
      (∀ t j, |h t j - modelStates m t j| ≤ (P^K)⁻¹) →
      expected m / 2 ≤ |(minorMatrix m h).det| := by
  have hc : Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => (minorMatrix m h).det) :=
    (continuous_det_function (Finite78.size78 8)).comp (continuous_pi fun i => continuous_pi fun j =>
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
end PaperII.WRChart
end

/-! Unconditional determinant windows, including the free translations
for the parabolic and central mixed tests. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.WRChart

theorem exact_table : CorrectTable := exact_expected
#print axioms exact_table

theorem margins : ∃ k : Model → ℕ, ∀ c, Margin c (k c) :=
  all_margins exact_table

theorem mixed_window :
    ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin 4 → Gp,
      MixedClose (P^k)⁻¹ B h → expected .Me/2 ≤ |(minorMatrix .Me h).det| :=
  Me_margin exact_table

#print axioms margins
#print axioms mixed_window
end PaperII.WRChart
end
