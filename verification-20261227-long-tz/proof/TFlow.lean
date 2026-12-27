import TPath

/-! II895–902, II926. Compare the four selected samples to the actual
normalized flow. The mixed comparison uses only the two active rates.
The parabolic estimate includes the term a·d' in b'. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

variable {g : ℝ → Gp} {α χ d : ℝ → ℝ} {δ B : ℝ}

theorem mixed_flow (hδ : 0 < δ) (h0 : g 0 = 0) (hg : FSystem g α χ d)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, FlowBounds .M5 δ B (α t) (χ t) (d t)) :
    Close .M5 δ B (fun i => g i.val) := by
  have ha := rate_bound_one h0 hg 0 (R:=δ/256) (by positivity) (fun t ht => hb t ht)
  constructor
  · intro i
    have h := ha _ (sample_time .M5 i)
    simp [modelStates,modelStatesQ,normalizedStateQ]
    linarith
  · intro i
    have h := flow_f h0 hg _ (sample_time .M5 i)
    simpa [modelStates,modelStatesQ,normalizedStateQ] using h.trans hδ.le

theorem parabolic_flow (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B)
    (h0 : g 0 = 0) (hg : FSystem g α χ d)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, FlowBounds .P4 δ B (α t) (χ t) (d t)) :
    Close .P4 δ B (fun i => g i.val) := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ha := rate_bound_zero h0 hg 0 (R:=δ^2/(256*B)) (by positivity)
    (fun t ht => (hb t ht).1)
  have hd := rate_bound_zero h0 hg 3 (R:=B/16) (by positivity) (fun t ht => (hb t ht).2.2)
  have he := rate_bound_zero h0 hg 4 (R:=4*(B/16)) (by positivity) hd
  have h₁ := rate_bound_one h0 hg 1 (R:=δ/128) (by positivity) (by
    intro t ht
    change |χ t + g t 0 * d t - 1| ≤ δ/128
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (hb t ht).2.1
      (mul_le_mul (ha t ht) (hb t ht).2.2 (abs_nonneg _) (by positivity))).trans ?_
    rw [show 4*(δ^2/(256*B))*(B/16) = δ^2/1024 by field_simp;ring]
    nlinarith only [hδ,hδ₁])
  have h₂ := rate_bound_linear h0 hg 2 (R:=4*(δ/128)) (by positivity) h₁
  have ha' : 4*(δ^2/(256*B)) ≤ δ^2/B := by
    rw [show 4*(δ^2/(256*B)) = δ^2/B/64 by field_simp;ring]
    linarith only [show 0 ≤ δ^2/B by positivity]
  refine ⟨fun i => (ha _ (sample_time .P4 i)).trans ha',?_,?_,
    fun i => (hd _ (sample_time .P4 i)).trans (by linarith only [hB]),
    fun i => (he _ (sample_time .P4 i)).trans (by linarith only [hB]),?_⟩
  · intro i
    simpa [modelStates,modelStatesQ,normalizedStateQ] using
      (h₁ _ (sample_time .P4 i)).trans (show 4*(δ/128) ≤ δ by linarith)
  · intro i
    simpa [modelStates,modelStatesQ,normalizedStateQ] using
      (h₂ _ (sample_time .P4 i)).trans (show 4*(4*(δ/128)) ≤ δ by linarith)
  · intro i
    simpa [modelStates,modelStatesQ,normalizedStateQ] using
      (flow_f h0 hg _ (sample_time .P4 i)).trans hδ.le

theorem cubic_flow (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (h0 : g 0 = 0) (hg : FSystem g α χ d)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |α t-1| ≤ δ/256 ∧ |χ t| ≤ δ/256 ∧ |d t-1| ≤ δ/256) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j : Fin 6,
      |g t j - ![t,t^2/2,t^3/6,t,t^2/2,t] j| ≤ δ := by
  have ha := rate_bound_one h0 hg 0 (R:=δ/256) (by positivity) (fun t ht => (hb t ht).1)
  have hd := rate_bound_one h0 hg 3 (R:=δ/256) (by positivity) (fun t ht => (hb t ht).2.2)
  have he := rate_bound_linear h0 hg 4 (R:=4*(δ/256)) (by positivity) hd
  have h₁ := rate_bound_linear h0 hg 1 (R:=13*(δ/256)) (by positivity) (by
    intro t ht
    have hD : |d t| ≤ 2 := by
      rw [← sub_add_cancel (d t) 1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      linarith only [(hb t ht).2.2,hδ₁]
    have ht' : |t| ≤ 4 := (abs_of_nonneg ht.1).trans_le ht.2
    change |χ t + g t 0 * d t - t| ≤ _
    rw [show χ t + g t 0 * d t - t = χ t + ((g t 0-t)*d t + t*(d t-1)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (hb t ht).2.1 (abs_add_le _ _)).trans ?_)
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (ha t ht) hD (abs_nonneg _) (by positivity)
    have h' := mul_le_mul ht' (hb t ht).2.2 (abs_nonneg _) (by norm_num)
    linarith only [h,h'])
  have h₂ := rate_bound_quadratic h0 hg 2 (R:=4*(13*(δ/256))) (by positivity) h₁
  intro t ht j
  fin_cases j
  · exact (ha t ht).trans (by linarith only [hδ])
  · exact (h₁ t ht).trans (by linarith only [hδ])
  · exact (h₂ t ht).trans (by linarith only [hδ])
  · exact (hd t ht).trans (by linarith only [hδ])
  · exact (he t ht).trans (by linarith only [hδ])
  · exact (flow_f h0 hg t ht).trans hδ.le

theorem normalized_flow (c : Model) {g : ℝ → Gp} {α χ d : ℝ → ℝ} {δ B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) ![α t,χ t,0,d t,0,1]) (Set.Icc (0:ℝ) 4) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, FlowBounds c δ B (α t) (χ t) (d t)) :
    Close c δ B (fun i => g i.val) := by
  cases c with
  | M5 => exact mixed_flow hδ h0 hg hb
  | P4 => exact parabolic_flow hδ hδ₁ hB h0 hg hb
  | C5 =>
    intro i j
    have h := cubic_flow hδ hδ₁ h0 hg hb _ (sample_time .C5 i) j
    fin_cases j <;> simpa [modelStates,modelStatesQ,normalizedStateQ] using h
  | C4 =>
    intro i j
    have h := cubic_flow hδ hδ₁ h0 hg hb _ (sample_time .C4 i) j
    fin_cases j <;> simpa [modelStates,modelStatesQ,normalizedStateQ] using h

#print axioms mixed_flow
#print axioms parabolic_flow
#print axioms cubic_flow
#print axioms normalized_flow
end PaperII.FChart
