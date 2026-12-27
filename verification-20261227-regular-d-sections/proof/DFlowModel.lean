import DSampleData

/-! I1672–1685, II816–837. Polynomial paths through the identity in
the original upper-affine coordinate order. The linear certificates
discard all three translations, even at the perturbation stage. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def keep (c : Cert) (j : Fin 6) : Prop :=
  j = 0 ∨ j = 1 ∨ j = 3 ∨ (c ≠ .L4 ∧ c ≠ .L5)

def shearRate : Cert → ℝ
  | .L4 | .L5 | .Q3 | .Q4 => 1
  | _ => 0

def axisRate : Cert → ℝ
  | .M5 | .R4 => 1
  | _ => 0

def endRate : Cert → ℝ
  | .Q3 | .Q4 | .P4 | .R4 => 1
  | _ => 0

def rates (c : Cert) : Gp := ![shearRate c,0,axisRate c,1,0,endRate c]

def modelPath (c : Cert) (t : ℝ) : Gp :=
  ![shearRate c * t, shearRate c * t^2 / 2,
    axisRate c * t + shearRate c * endRate c * t^3 / 6,
    t, endRate c * t^2 / 2, endRate c * t]

theorem model_zero (c : Cert) : modelPath c 0 = 0 := by
  ext j
  fin_cases j <;> norm_num [modelPath]

theorem model_derivative (c : Cert) (t : ℝ) :
    HasDerivAt (modelPath c) (originalUpperBodyVelocity (modelPath c t) (rates c)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  have ht := hasDerivAt_id' t
  fin_cases j
  · simpa [originalUpperBodyVelocity,rates,modelPath] using ht.const_mul (shearRate c)
  · change HasDerivAt (fun x => shearRate c*x^2/2) (0 + shearRate c*t*1) t
    convert ((ht.pow 2).const_mul (shearRate c)).div_const 2 using 1
    norm_num
    ring
  · change HasDerivAt (fun x => axisRate c*x + shearRate c*endRate c*x^3/6)
      (axisRate c + shearRate c*t*0 + shearRate c*t^2/2*endRate c) t
    convert (ht.const_mul (axisRate c)).add
      (((ht.pow 3).const_mul (shearRate c * endRate c)).div_const 6) using 1
    norm_num
    ring
  · exact ht
  · change HasDerivAt (fun x => endRate c*x^2/2) (0 + t*endRate c) t
    convert ((ht.pow 2).const_mul (endRate c)).div_const 2 using 1
    norm_num
    ring
  · simpa [originalUpperBodyVelocity,rates,modelPath] using ht.const_mul (endRate c)

theorem model_nodes (c : Cert) (i : Fin c.m) :
    modelPath c i.val = modelStates c i := by
  cases c <;> ext j <;> fin_cases j <;>
    norm_num [modelStates,modelStatesQ,normalizedStateQ,modelPath,shearRate,axisRate,endRate]

theorem model_rate_bound (c : Cert) (j : Fin 6) : |rates c j| ≤ 1 := by
  cases c <;> fin_cases j <;> norm_num [rates,shearRate,axisRate,endRate]

theorem model_prefix_bound (c : Cert) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 4) :
    |modelPath c t 0| ≤ 4 ∧ |modelPath c t 1| ≤ 8 ∧ |modelPath c t 3| ≤ 4 := by
  have hs : |shearRate c| ≤ 1 := model_rate_bound c 0
  have hv : |t| ≤ 4 := (abs_of_nonneg ht.1).trans_le ht.2
  have ht2 : |t|^2 ≤ 4^2 := pow_le_pow_left₀ (abs_nonneg t) hv 2
  change |shearRate c*t| ≤ 4 ∧ |shearRate c*t^2/2| ≤ 8 ∧ |t| ≤ 4
  rw [abs_mul,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨?_,?_,hv⟩
  · linarith only [mul_le_mul hs hv (abs_nonneg t) zero_le_one]
  · linarith only [mul_le_mul hs ht2 (sq_nonneg _) zero_le_one]

theorem node_time (c : Cert) (i : Fin c.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have hm : c.m ≤ 5 := by cases c <;> decide
  have hi : i.val ≤ 4 := by omega
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩

#print axioms model_zero
#print axioms model_derivative
#print axioms model_nodes
#print axioms model_rate_bound
#print axioms model_prefix_bound
#print axioms node_time
end PaperII.DChart
