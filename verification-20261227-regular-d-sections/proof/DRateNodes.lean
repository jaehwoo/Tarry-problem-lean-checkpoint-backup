import DScaledFlow

/-! II837. A body-rate estimate on the common short interval implies
the certificate-specific determinant comparison in the physical frame. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def RateClose (r : Row) (K : ℕ) (P A H V W : ℝ) (v : ℝ → Gp) : Prop :=
  ∃ (s : Fin 3 → ℝ) (ε : ℝ), (∀ i, TwoSidedPowerBound P A (s i)) ∧
    0 ≤ ε ∧ ε ≤ 1 ∧ 2000*ε ≤ P^(-(K:ℝ)) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep r.cert j →
      |scaled r H V W s (v t) j - rates r.cert j| ≤ ε

theorem rate_nodes {r : Row} {K : ℕ} {P A H V W : ℝ} {v x : ℝ → Gp}
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) (hx : x 0 = 0)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t)
    (h : RateClose r K P A H V W v) :
    ∃ p, Normal r K P A H V W p ∧ Compatible r.cert (fun i => x i.val) p := by
  obtain ⟨s,ε,hs,he,he1,heK,hr⟩ := h
  have hc := coarse_ne r hH hV hW
  have hs' : ∀ i, s i ≠ 0 := fun i => (hs i).1
  let g := fun t => scaled r H V W s (x t)
  have h0 : g 0 = 0 := by
    funext j
    by_cases hq : r.cert = .P4 <;> fin_cases j <;>
      simp [g,scaled,diagonalState,active,hq,hx]
  have hf := flow_nodes r.cert g (fun t => scaled r H V W s (v t)) he he1 h0
    (fun t ht => diagonal_deriv _ (fun i => inv_ne_zero (hs' i))
      (diagonal_deriv _ (fun i => inv_ne_zero (hc i)) (active_deriv _ (hd t ht)))) hr
  let z : Fin r.cert.m → Gp := fun i => g i.val
  refine ⟨fun i => active r.cert (x i.val),⟨s,completeNodes r.cert z,hs,?_,?_⟩,?_⟩
  · intro i j
    by_cases hj : keep r.cert j
    · simpa only [completeNodes,if_pos hj,z] using (hf i j hj).trans heK
    · simp only [completeNodes,if_neg hj,sub_self,abs_zero]
      exact (mul_nonneg (by norm_num) he).trans heK
  · have ha := fill_linear r.cert (coarse r H V W) s z
    simp only [z,g,scaled,diagonalState_inverse_reverse s hs',
      diagonalState_inverse_reverse _ hc] at ha
    exact ha
  · by_cases hp : r.cert = .P4
    · refine Or.inr ⟨hp,fun i => ?_⟩
      simp [active,hp]
    · exact Or.inl (by funext i; simp [active,hp])

#print axioms rate_nodes
end PaperII.DChart
