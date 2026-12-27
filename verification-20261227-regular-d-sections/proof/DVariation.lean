import DFreeze
import DWitness

/-! II837–845. Relative variation on the rescaled interval, with the
reference comparison imposed only at time zero. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def Rel (ε a b : ℝ) : Prop := |a-b| ≤ ε*|b|

theorem Rel.mul {ε a b : ℝ} (h : Rel ε a b) (c : ℝ) : Rel ε (c*a) (c*b) := by
  unfold Rel
  rw [← mul_sub,abs_mul,abs_mul,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

theorem Rel.bound {ε a b : ℝ} (h : Rel ε a b) (he : ε ≤ 1) : |a| ≤ 2*|b| := by
  have ha := abs_add_le (a-b) b
  rw [sub_add_cancel] at ha
  unfold Rel at h
  linarith only [ha,h,mul_le_mul_of_nonneg_right he (abs_nonneg b)]

theorem rel_of_jet {f d : ℝ → ℝ} {D H U ε : ℝ}
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt f (D*d t) (Set.Icc 0 4) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ (2*U/H)*(U*|f 0|))
    (hsmall : 8*|D| *U^2 ≤ ε*H) (hH : 0 < H) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, Rel ε (f t) (f 0) := by
  let C := |D| *((2*U/H)*(U*|f 0|))
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _)
    ((abs_nonneg (d 0)).trans (hb 0 ⟨le_rfl,by norm_num⟩))
  have hD (t : ℝ) (ht : t ∈ Set.Ico 0 4) : ‖D*d t‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t (Set.Ico_subset_Icc_self ht)) (abs_nonneg _)
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f':=fun y => D*d y) hd hD t ht
  rw [Real.norm_eq_abs,sub_zero] at h
  refine (h.trans (mul_le_mul_of_nonneg_left ht.2 hC)).trans ?_
  calc
    C*4 = (8*|D| *U^2/H)*|f 0| := by unfold C; ring
    _ ≤ ε*|f 0| := mul_le_mul_of_nonneg_right ((div_le_iff₀ hH).mpr hsmall) (abs_nonneg _)

private theorem rel_diagonal {ε : ℝ} {a b : Gp} (c : Cert) (s : Fin 3 → ℝ)
    (h : ∀ j, Rel ε (a j) (b j)) (j : Fin 6) :
    Rel ε (diagonalState s (active c a) j) (diagonalState s (active c b) j) := by
  have ha (i : Fin 6) : Rel ε (active c a i) (active c b i) := by
    by_cases hc : c = .P4
    · have hz : Rel ε 0 0 := by simp [Rel]
      fin_cases i <;> simp only [active,if_pos hc]
      · exact hz
      · exact hz
      · exact hz
      · exact h 3
      · exact h 4
      · exact h 5
    · simpa only [active,if_neg hc] using h i
  fin_cases j
  · exact (ha 0).mul (s 0 / s 1)
  · exact (ha 1).mul (s 0 / s 2)
  · exact (ha 2).mul (s 0)
  · exact (ha 3).mul (s 1 / s 2)
  · exact (ha 4).mul (s 1)
  · exact (ha 5).mul (s 2)

theorem reference_close {r : Row} {K : ℕ} {P A H V W ε : ℝ} {s : Fin 3 → ℝ} {v : ℝ → Gp}
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    (hs : ∀ i, TwoSidedPowerBound P A (s i / coarse r H V W i))
    (he : 0 ≤ ε) (he1 : 3*ε ≤ 1) (heK : 6000*ε ≤ P^(-(K:ℝ)))
    (hr : RawClose r.cert ε s (v 0))
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, Rel ε (v t j) (v 0 j)) :
    RateClose r K P A H V W v := by
  refine ⟨fun i => s i / coarse r H V W i,3*ε,hs,by positivity,he1,by linarith only [heK],?_⟩
  intro t ht j hj
  rw [scaled_freeze r s (v t) hH hV hW]
  let z := fun y => diagonalState (fun i => (s i)⁻¹) (active r.cert (v y)) j
  have h0 : |z 0 - rates r.cert j| ≤ ε :=
    hr.bound (fun i h => (hs i).1 (by rw [h,zero_div])) j hj
  have hz : |z 0| ≤ 2 := by
    have ha := abs_add_le (z 0 - rates r.cert j) (rates r.cert j)
    rw [sub_add_cancel] at ha
    linarith only [ha,h0,he1,model_rate_bound r.cert j]
  have hvar : |z t - z 0| ≤ ε*|z 0| :=
    rel_diagonal r.cert (fun i => (s i)⁻¹) (hv t ht) j
  change |z t - rates r.cert j| ≤ 3*ε
  exact (abs_sub_le (z t) (z 0) (rates r.cert j)).trans
    (by linarith only [h0,hvar,mul_le_mul_of_nonneg_left hz he])

#print axioms Rel.mul
#print axioms Rel.bound
#print axioms rel_of_jet
#print axioms reference_close
end PaperII.DChart
