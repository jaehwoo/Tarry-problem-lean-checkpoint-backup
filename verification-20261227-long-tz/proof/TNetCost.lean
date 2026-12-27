import TDimensions

/-! Polynomial factors for the slice net and the ordered net. All seven
regimes can use one radius exponent chosen before the parameter P. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

variable {W B P t : ℝ}

private theorem net_polynomials (h : 8 ≤ W) :
    radius W ≤ W^11 ∧ orderedRadius W ≤ W^11 ∧
    boxFactor W ≤ W^11 ∧ orderedFactor W ≤ W^11 ∧ 972 ≤ W^11 := by
  have h1 : 1 ≤ W := by linarith
  have hp (i : ℕ) (hi : i ≤ 7) : W^i ≤ W^7 := pow_le_pow_right₀ h1 hi
  have hw : 972 ≤ W^4 :=
    (by norm_num : (972:ℝ) ≤ 8^4).trans (pow_le_pow_left₀ (by norm_num) h 4)
  have h11 : 972*W^7 ≤ W^11 := (mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ W^7)).trans_eq (by rw [← pow_add])
  have h0 := one_le_pow₀ (n:=7) h1
  have hW : W ≤ W^7 := by simpa only [pow_one] using hp 1 (by decide)
  unfold radius orderedRadius boxFactor orderedFactor prodCost
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h11,h0,hW,hp 2 (by decide),
    hp 3 (by decide),hp 4 (by decide),hp 5 (by decide),hp 6 (by decide)]

private theorem net_costs (h : 8 ≤ W) :
    3*W^2 ≤ W^73 ∧ 162*(boxFactor W)^4 ≤ W^73 ∧ orderedCost W ≤ W^73 := by
  obtain ⟨_,_,hb,ho,hc⟩ := net_polynomials h
  have h1 : 1 ≤ W := by linarith
  refine ⟨?_,?_,?_⟩
  · calc
      3*W^2 ≤ W^11*W^2 := by gcongr; linarith
      _ ≤ W^73 := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
  · have : 0 ≤ boxFactor W := by unfold boxFactor; positivity
    calc
      162*(boxFactor W)^4 ≤ W^11*(W^11)^4 := by gcongr; linarith
      _ ≤ W^73 := by rw [← pow_mul,← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
  · have : 0 ≤ orderedFactor W := by unfold orderedFactor prodCost; positivity
    calc
      orderedCost W ≤ W^11*(W^11)^5*W^7 := by unfold orderedCost; gcongr
      _ = W^73 := by rw [← pow_mul,← pow_add,← pow_add]

structure NetBounds (P t B W : ℝ) : Prop where
  scale : 1 ≤ B
  large : (B^29)^2 ≤ W
  width : B^40 ≤ W
  small : 3*W^2 ≤ B^20000
  slice : 162*(boxFactor W)^4 ≤ B^20000
  ordered : orderedCost W*(B^29)^2 ≤ B^20000
  rad : radius W ≤ P^t
  ordRad : orderedRadius W ≤ P^t

theorem net_bounds (n : ℕ) :
    ∃ t : ℝ, ∀ {P B : ℝ}, 8 ≤ B → B = P^n → NetBounds P t B (100*(B^40)^3) := by
  refine ⟨((n*20000:ℕ):ℝ),?_⟩
  intro P B h hb
  have h1 : 1 ≤ B := by linarith
  let W := 100*(B^40)^3
  have hW : B^40 ≤ W := by
    unfold W
    rw [← pow_mul]
    exact (pow_le_pow_right₀ h1 (by decide : 40 ≤ 40*3)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h8 : 8 ≤ W := h.trans ((by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 40) : B ≤ B^40).trans hW)
  have h123 : W ≤ B^123 := by
    have h3 : 100 ≤ B^3 :=
      (by norm_num : (100:ℝ) ≤ 8^3).trans (pow_le_pow_left₀ (by norm_num) h 3)
    exact (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (B^40)^3)).trans_eq
      (by rw [← pow_mul,← pow_add])
  have h73 : W^73*(B^29)^2 ≤ B^20000 := by
    calc
      _ ≤ (B^123)^73*(B^29)^2 := by gcongr
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h1 (by decide)
  have h73' : W^73 ≤ B^20000 := (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (n:=2) (one_le_pow₀ (n:=29) h1))).trans h73
  have h11 : W^11 ≤ P^((n*20000:ℕ):ℝ) := by
    rw [Real.rpow_natCast,pow_mul,← hb]
    exact (pow_le_pow_right₀ (show 1 ≤ W by linarith) (by decide : 11 ≤ 73)).trans h73'
  obtain ⟨hr,ho,_⟩ := net_polynomials h8
  obtain ⟨hsm,hsl,hord⟩ := net_costs h8
  refine ⟨h1,?_,hW,hsm.trans h73',hsl.trans h73',?_,hr.trans h11,ho.trans h11⟩
  · rw [← pow_mul,← pow_mul]
    exact (pow_le_pow_right₀ h1 (by decide : 29*2 ≤ 40*3)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · exact (mul_le_mul_of_nonneg_right hord (sq_nonneg _)).trans h73

#print axioms net_polynomials
#print axioms net_costs
#print axioms net_bounds
end PaperII.FChart
