import TPath

/-! I1569, II904–912. Uniform bounds on the gauged path, before the
bounded comparisons. Both signs of the body speed w are allowed. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

theorem coord_width {g b : ℝ → Gp} (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) (b t)) (Set.Icc (0:ℝ) 4) t)
    (j : Fin 6) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |originalUpperBodyVelocity (g t) (b t) j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  let f := fun t => g t j
  let v := fun t => originalUpperBodyVelocity (g t) (b t) j
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt f (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => hasDerivWithinAt_pi.mp (hg t ht) j
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ R :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : f 0 = 0 := by simp [f,h0]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

theorem physical_box (g : ℝ → Gp) (α χ d : ℝ → ℝ) (w : ℝ)
    {H B R V U : ℝ} (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) ![w*α t,w*χ t,0,w*d t,0,w]) (Set.Icc (0:ℝ) 4) t)
    (hH : 0 < H) (hB : 1 ≤ B) (hR : 0 ≤ R) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hw : |w| ≤ H) (hcap : R*U ≤ B*H*V)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4,
      H*|α t| ≤ B*R ∧ H*|χ t| ≤ B*V ∧ H^2*|d t| ≤ B*U) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t 0| ≤ (100*B^3)*R ∧ |g t 1| ≤ (100*B^3)*V ∧
      |g t 2| ≤ (100*B^3)*(H*V) ∧ |g t 3| ≤ (100*B^3)*U/H ∧
      |g t 4| ≤ (100*B^3)*U ∧ |g t 5| ≤ (100*B^3)*H := by
  have hB' : B ≤ B^3 := by simpa only [pow_one] using pow_le_pow_right₀ hB (by decide : 1 ≤ 3)
  have hc : 4*B ≤ 100*B^3 := by linarith
  have he : 16*B ≤ 100*B^3 := by linarith
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) : |w*d t| ≤ B*U/H := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
    rw [le_div_iff₀ hH,show H*|d t| * H = H^2*|d t| by ring]
    exact (hb t ht).2.2
  have ha := coord_width h0 hg 0 (R:=B*R) (by positivity) (by
    intro t ht
    change |w*α t| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans (hb t ht).1)
  have hd := coord_width h0 hg 3 (R:=B*U/H) (by positivity) hD
  have hf := coord_width h0 hg 5 hH.le (fun _ _ => hw)
  have h₁ := coord_width h0 hg 1 (R:=5*B^3*V) (by positivity) (by
    intro t ht
    change |w*χ t + g t 0 * (w*d t)| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hwχ := (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans (hb t ht).2.1
    have hAD := mul_le_mul (ha t ht) (hD t ht) (abs_nonneg _) (by positivity)
    refine (add_le_add hwχ hAD).trans ?_
    have h₃ : 4*(B*R)*(B*U/H) ≤ 4*B^3*V := by
      calc
        _ = (4*B^2/H)*(R*U) := by ring
        _ ≤ (4*B^2/H)*(B*H*V) := mul_le_mul_of_nonneg_left hcap (by positivity)
        _ = _ := by field_simp;ring
    linarith only [h₃,mul_le_mul_of_nonneg_right hB' hV])
  have h₂ := coord_width h0 hg 2 (R:=20*B^3*(H*V)) (by positivity) (by
    intro t ht
    change |0 + g t 0*0 + g t 1*w| ≤ _
    rw [mul_zero,zero_add,zero_add,abs_mul]
    exact (mul_le_mul (h₁ t ht) hw (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have h₄ := coord_width h0 hg 4 (R:=4*B*U) (by positivity) (by
    intro t ht
    change |0 + g t 3*w| ≤ _
    rw [zero_add,abs_mul]
    exact (mul_le_mul (hd t ht) hw (abs_nonneg _) (by positivity)).trans_eq (by field_simp;ring))
  intro t ht
  refine ⟨(ha t ht).trans ?_,(h₁ t ht).trans ?_,(h₂ t ht).trans ?_,
    (hd t ht).trans ?_,(h₄ t ht).trans ?_,(hf t ht).trans ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hR
  · linarith only [show 0 ≤ B^3*V by positivity]
  · linarith only [show 0 ≤ B^3*(H*V) by positivity]
  · rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hU) hH.le
  · linarith only [mul_le_mul_of_nonneg_right he hU]
  · exact mul_le_mul_of_nonneg_right (by linarith) hH.le

#print axioms coord_width
#print axioms physical_box
end PaperII.FChart
