import DFlowModel

/-! II837. Stability of normalized samples on a closed, one-sided
interval. Integrating the triangular equations by the mean value
bound reproduces each layer of the ordered exponential. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

private theorem flow_coord (c : Cert) {g b : ℝ → Gp} (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) (b t)) (Set.Icc (0:ℝ) 4) t)
    (j : Fin 6) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |originalUpperBodyVelocity (g t) (b t) j -
        originalUpperBodyVelocity (modelPath c t) (rates c) j| ≤ D) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - modelPath c t j| ≤ 4*D := by
  let f := fun t => g t j - modelPath c t j
  let v := fun t => originalUpperBodyVelocity (g t) (b t) j -
    originalUpperBodyVelocity (modelPath c t) (rates c) j
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt f (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (hg t ht) j).sub
      (hasDerivAt_pi.mp (model_derivative c t) j).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ D :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : f 0 = 0 := by simp [f,h0,model_zero]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hD)

private theorem flow_product {a A b B r R ε : ℝ}
    (he : ε ≤ 1) (ha : |a-A| ≤ r) (hA : |A| ≤ R)
    (hb : |b-B| ≤ ε) (hB : |B| ≤ 1) :
    |a*b-A*B| ≤ r*2 + R*ε := by
  have h : |b| ≤ 2 := by
    calc
      _ = |(b-B)+B| := by rw [sub_add_cancel]
      _ ≤ |b-B| + |B| := abs_add_le _ _
      _ ≤ 2 := by linarith only [hb,hB,he]
  rw [show a*b-A*B = (a-A)*b + A*(b-B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha h (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA))

private theorem diff_pair {a b u v r s : ℝ} (ha : |a-u| ≤ r) (hb : |b-v| ≤ s) :
    |a+b-(u+v)| ≤ r+s := by
  rw [show a+b-(u+v) = (a-u)+(b-v) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem flow_stability (c : Cert) (g b : ℝ → Gp) {ε : ℝ}
    (he : 0 ≤ ε) (hε : ε ≤ 1) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) (b t)) (Set.Icc (0:ℝ) 4) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep c j → |b t j - rates c j| ≤ ε) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep c j → |g t j - modelPath c t j| ≤ 500*ε := by
  have hk0 : keep c 0 := Or.inl rfl
  have hk1 : keep c 1 := Or.inr (Or.inl rfl)
  have hk3 : keep c 3 := Or.inr (Or.inr (Or.inl rfl))
  have ha := flow_coord c h0 hg 0 he (fun t ht => hb t ht 0 hk0)
  have hd := flow_coord c h0 hg 3 he (fun t ht => hb t ht 3 hk3)
  have hlin := flow_coord c h0 hg 1 (D := 13*ε) (by positivity) (by
    intro t ht
    have h := flow_product hε (ha t ht) (model_prefix_bound c ht).1
      (hb t ht 3 hk3) (model_rate_bound c 3)
    exact (diff_pair (hb t ht 1 hk1) h).trans_eq (by ring))
  intro t ht j hj
  rcases hj with h|h|h|hc
  · subst j
    exact (ha t ht).trans (by linarith only [he])
  · subst j
    exact (hlin t ht).trans (by linarith only [he])
  · subst j
    exact (hd t ht).trans (by linarith only [he])
  have hk (k : Fin 6) : keep c k := Or.inr (Or.inr (Or.inr hc))
  have hf := flow_coord c h0 hg 5 he (fun u hu => hb u hu 5 (hk 5))
  have hy := flow_coord c h0 hg 4 (D := 13*ε) (by positivity) (by
    intro u hu
    have h := flow_product hε (hd u hu) (model_prefix_bound c hu).2.2
      (hb u hu 5 (hk 5)) (model_rate_bound c 5)
    exact (diff_pair (hb u hu 4 (hk 4)) h).trans_eq (by ring))
  have hx := flow_coord c h0 hg 2 (D := 125*ε) (by positivity) (by
    intro u hu
    have h := flow_product hε (ha u hu) (model_prefix_bound c hu).1
      (hb u hu 4 (hk 4)) (model_rate_bound c 4)
    have h' := flow_product hε (hlin u hu) (model_prefix_bound c hu).2.1
      (hb u hu 5 (hk 5)) (model_rate_bound c 5)
    exact (diff_pair (diff_pair (hb u hu 2 (hk 2)) h) h').trans_eq (by ring))
  fin_cases j
  · exact (ha t ht).trans (by linarith only [he])
  · exact (hlin t ht).trans (by linarith only [he])
  · exact (hx t ht).trans_eq (by ring)
  · exact (hd t ht).trans (by linarith only [he])
  · exact (hy t ht).trans (by linarith only [he])
  · exact (hf t ht).trans (by linarith only [he])

theorem flow_nodes (c : Cert) (g b : ℝ → Gp) {ε : ℝ}
    (he : 0 ≤ ε) (hε : ε ≤ 1) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) (b t)) (Set.Icc (0:ℝ) 4) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep c j → |b t j - rates c j| ≤ ε) :
    ∀ i : Fin c.m, ∀ j, keep c j → |g i.val j - modelStates c i j| ≤ 2000*ε := by
  intro i j hj
  rw [← model_nodes c i]
  exact (flow_stability c g b he hε h0 hg hb _ (node_time c i) j hj).trans
    (by linarith only [he])

#print axioms flow_stability
#print axioms flow_nodes
end PaperII.DChart
